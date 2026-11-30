/-
Copyright (c) 2026 Elimia (Sehun Kim). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elimia (Sehun Kim)
-/

module

public import Cslib.Init
public meta import Lean.Elab.Notation

/-! # Embedded Notation

EmbeddedNotation is a Lean 4 library for defining domain-specific notation inside
Lean terms. Each embedded syntax category has its own grammar and precedence rules. This library
make it easy to declare a new syntax category, make a syntax inside, set parenthesizer,
implement macro rules, pretty-print terms.

## Example

```
inductive Expr where
  | lit : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

declare_embedded "⟦" expr "⟧" (antiquotation := "~")

embedded_notation:max n:num : expr => Expr.lit n
embedded_infixl:60 " + " : expr => Expr.add
embedded_infixl:70 " * " : expr => Expr.mul

example : ⟦ 1 + 2 * 3 ⟧ = Expr.add (.lit 1) (.mul (.lit 2) (.lit 3)) := rfl

example (e : Expr) : ⟦ ~e + 1 ⟧ = Expr.add e (.lit 1) := rfl
```

# References
* <https://web.archive.org/web/20250622085643/https://lean-lang.org/blog/2024-3-21-quasiquotation-with-binders-a-lean-metaprogramming-example/>

-/

open Lean Elab Command Syntax
open Lean.Parser
open Lean.Parser.Command
open Lean.Parser.Term hiding macroArg

namespace EmbeddedNotation

public meta section

/-- The syntax for antiquotation option
"(antiquotation := str[,str]?)" -/
def embeddedAntiQuotationOption := leading_parser
  atomic ("(" >> nonReservedSymbol "antiquotation") >>
  " := " >> (strLit >> optional ("," >> strLit)) >> ")"

/-- The syntax for the form of id:prec -/
def identPrecItem := leading_parser
  Parser.ident >> optional (atomic (checkNoWsBefore "no space before ':'" >> ":" >>
    precedenceParser 0))

/-- The syntax for the form of id:cat:prec -/
def identCatPrecItem := leading_parser
  atomic (Parser.ident >> checkNoWsBefore "no space before ':'" >> ":" >> Parser.ident) >>
  optional (atomic (checkNoWsBefore "no space before ':'" >> ":" >> precedenceParser 0))

/-- The syntax for the embedded notation item -/
def embeddedNotationItem := leading_parser
  strLit <|> Syntax.unicodeAtom <|>
  atomic (identPrecItem >> notFollowedBy (checkNoWsBefore "no space before ':'" >> ":")
    "expected a complete notation item") <|> identCatPrecItem

/--
`declare_embedded` Declares a syntax category with quoted with wrapper.

Declaring an embedded syntax category also declares unexpander
that prints pretty-printing ,parenthesizer and antiquotation syntax.

The syntax must be a form of

```
  declare_embedded str catName str ((antiquotation := ... ))?.
```

prefix or suffix can be ommited by giving empty string "".

Use `(antiquotation := "~")` for a prefix or `(antiquotation := "[", "]")` for paired delimiters.
The default antiquotation symbol is "~". An empty side is omitted.
-/
@[command_parser] meta def declareEmbedded := leading_parser
  optional docComment >> "declare_embedded" >> ppSpace >> strLit >> ppSpace >> Term.ident >>
  ppSpace >> strLit >> ppSpace >> optional embeddedAntiQuotationOption


/--
`embedded_notation` is the command for defining new syntax in embedded syntax category.

embeddedNotationItem not only takes notation items but also takes macro arguments in the form of
`id:cat:prec` and parser that produces no node like `ppSpace`.

It registers a syntax, macro, and unexpander like Lean default notation.

```
command ::= ...
      docComment?
      attributes?
      attrKind notation(:prec)? ((name := ident))?
        ((priority := prio))? embeddedNotationItem* : ident : cat => term

embeddedNotationItem ::=
    | str
    | unicode(...)
    | ident(:prec)?
    | ident:ident(:prec)?

```
-/
@[command_parser] def embeddedNotation := leading_parser
  optional docComment >> optional Parser.Term.attributes >> attrKind >>
  "embedded_notation" >> optPrecedence >> optNamedName >> optNamedPrio >>
  many (ppSpace >> embeddedNotationItem) >> atomic (" : " >> Parser.ident) >> darrow >> termParser

private structure EmbeddingSyntaxStructure where
  quotationKind : SyntaxNodeKind
  antiquotationKind : SyntaxNodeKind
  quotationPrefix : String
  quotationSuffix : String
  antiquotationPrefix : String
  antiquotationSuffix : String

private structure VarCapture where
  name : Ident
  kind : Ident
  pseudo : Bool
  embedding : Option EmbeddingSyntaxStructure

private inductive EmbeddedNotationItem where
| unboundParser (parser : Ident) (prec : Option (TSyntax `prec)): EmbeddedNotationItem
| stringKind ( stx : Syntax ) : EmbeddedNotationItem
| unicodeKind ( stx : Syntax ) : EmbeddedNotationItem
| binder (name : Ident) (parser : Ident) (prec : Option (TSyntax `prec)) : EmbeddedNotationItem


private initialize embeddingEnv :
    SimplePersistentEnvExtension
      (Name × EmbeddingSyntaxStructure) (NameMap EmbeddingSyntaxStructure) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (name, emb) => state.insert name emb
    addImportedFn := fun modules =>
      modules.foldl (fun state entries =>
        entries.foldl (fun state (name, emb) => state.insert name emb) state) {}
  }

private def getEmbeddingSyntaxStructure (cat : Ident) :
  CommandElabM (Option EmbeddingSyntaxStructure) := do
    let name := cat.getId.eraseMacroScopes
    match (embeddingEnv.getState (← getEnv)).find? name with
    | some embedding => return some embedding
    | none => return none

/-- Add delimiters to argSyntax
-/
private def mkQuotSyntax (kind : SyntaxNodeKind) (prefixStr suffixStr : String) (argSyntax : Syntax)
  : Syntax :=
    let body := #[]
    let body := if prefixStr.isEmpty then body else body.push (mkAtom prefixStr)
    let body := body.push argSyntax
    let body := if suffixStr.isEmpty then body else body.push (mkAtom suffixStr)
    Syntax.node (SourceInfo.fromRef argSyntax) kind body

private def EmbeddingSyntaxStructure.quote
  (emb : EmbeddingSyntaxStructure) (stx : Syntax) : Syntax :=
    mkQuotSyntax emb.quotationKind emb.quotationPrefix emb.quotationSuffix stx

private def EmbeddingSyntaxStructure.antiquote (emb : EmbeddingSyntaxStructure) (stx : Syntax)
  : Syntax :=
    mkQuotSyntax emb.antiquotationKind emb.antiquotationPrefix emb.antiquotationSuffix stx

/-- Dropping the outer delimiters or produce antiquotation.
  ⟪x⟫ produce x
  x produce ~x
-/
def antiquotationUnexpander (cat : SyntaxNodeKind)
  (quotationKind antiquotationKind : SyntaxNodeKind)
  (antiquotationPrefixStr antiquotationSuffixStr : String) (bodypos : Nat) (stx : Syntax)
    : TSyntax cat :=
    if stx.isOfKind quotationKind then
      { raw := stx[bodypos] }
    else
      { raw := mkQuotSyntax antiquotationKind antiquotationPrefixStr antiquotationSuffixStr stx }

private def addUnexpander (attrKind : TSyntax ``attrKind)
 (pat template : Term) : CommandElabM Unit := do
    let unexpandCmd? ← liftMacroM <| (mkUnexpander attrKind pat template).run
    match unexpandCmd? with
    | some unexpandCmd => elabCommand unexpandCmd
    | _ => return ()

private def removeScopedAttribute (kind : TSyntax ``attrKind) :
    CommandElabM (TSyntax ``attrKind) :=
  if kind matches `(attrKind| scoped) then `(attrKind| ) else pure kind

private def mkParenthesizerTemplate
    (doc : Option (TSyntax `Lean.Parser.Command.docComment))
    (cat : Ident) (catKind parens : SyntaxNodeKind) :
    CommandElabM (TSyntax `command) :=
  let name := cat.getId.eraseMacroScopes
  `(
    $[$doc:docComment]?
    @[category_parenthesizer $cat]
    meta def $(mkIdent (`_root_ ++ catKind ++ `parenthesizer)) :
        Lean.PrettyPrinter.CategoryParenthesizer := fun prec => do
      let info ← Lean.MonadRef.mkInfoFromRefPos
      Lean.PrettyPrinter.Parenthesizer.maybeParenthesize $(quote name) true
        (fun stx => Syntax.node3 info $(quote parens)
          (mkAtom "(") stx (mkAtom ")")) prec
        (Lean.PrettyPrinter.Parenthesizer.parenthesizeCategoryCore $(quote name) prec))

/-- The elaboration function for `declare_embedded` -/
@[command_elab declareEmbedded] def elabDeclareEmbedded : CommandElab := fun stx => do
  -- parsing
  let (doc, catId,quotPrefix,quotSuffix,antiquotPrefix,antiquotSuffix) ←
    match stx with
    | `($[$docString]? declare_embedded $quotPrefix:str $catId:ident $quotSuffix:str) =>
      pure (docString, catId, quotPrefix, quotSuffix, quote "~", quote "")
    | `($[$docString]? declare_embedded $quotPrefixStr:str $catId:ident $quotSuffixStr:str
      (antiquotation := $antiquotPrefix:str $[,$antiquotSuffix?:str]?)) =>
      match antiquotSuffix? with
      | some antiquotRight =>
        pure (docString, catId, quotPrefixStr, quotSuffixStr, antiquotPrefix, antiquotRight)
      | none => pure (docString, catId, quotPrefixStr, quotSuffixStr, antiquotPrefix, quote "")
    | _ => throwErrorAt stx "expected a quotation string or a pair of quotation strings"
  -- validity check
  let quotPrefixIsEmpty := quotPrefix.getString.all Char.isWhitespace
  let quotSuffixIsEmpty := quotSuffix.getString.all Char.isWhitespace
  let antiquotPrefixIsEmpty := antiquotPrefix.getString.all Char.isWhitespace
  let antiquotSuffixIsEmpty := antiquotSuffix.getString.all Char.isWhitespace
  let quotTemplate ←
    if !quotPrefixIsEmpty then
      if !quotSuffixIsEmpty then
        `($[$doc:docComment]? syntax:max $quotPrefix:str
            $(← `(stx| $catId:ident)):stx $quotSuffix:str : term)
      else
        `($[$doc:docComment]? syntax:max $quotPrefix:str $(← `(stx| $catId:ident)):stx : term)
    else
      if !quotSuffixIsEmpty then
        `($[$doc:docComment]? syntax:max $(← `(stx| $catId:ident)):stx $quotSuffix:str : term)
      else
        throwErrorAt stx "a quotation needs at least one nonempty delimiter"
  let antiquotTemplate ←
    if !antiquotPrefixIsEmpty then
      if !antiquotSuffixIsEmpty then
        `($[$doc:docComment]? syntax:max $antiquotPrefix:str term:max $antiquotSuffix:str : $catId)
      else
        `($[$doc:docComment]? syntax:max $antiquotPrefix:str term:max : $catId)
    else
      if !antiquotSuffixIsEmpty then
        `($[$doc:docComment]? syntax:max term:max $antiquotSuffix:str : $catId)
      else
        throwErrorAt stx "an antiquotation needs at least one nonempty delimiter"
  let catName := catId.getId.eraseMacroScopes
  if (embeddingEnv.getState (← getEnv)).contains catName then
    throwErrorAt catId "embedded category '{catName}' is already declared"
  -- declare syntax category
  elabCommand (← `($[$doc:docComment]?declare_syntax_cat $catId))
  let quotationKind ← elabSyntax quotTemplate
  let antiquotationKind ← elabSyntax antiquotTemplate
  let embedding : EmbeddingSyntaxStructure := {
    quotationKind := quotationKind
    antiquotationKind := antiquotationKind
    quotationPrefix := if quotPrefixIsEmpty then "" else quotPrefix.getString
    quotationSuffix := if quotSuffixIsEmpty then "" else quotSuffix.getString
    antiquotationPrefix := if antiquotPrefixIsEmpty then "" else antiquotPrefix.getString
    antiquotationSuffix := if antiquotSuffixIsEmpty then "" else antiquotSuffix.getString
  }
  modifyEnv fun env => embeddingEnv.addEntry env (catName, embedding)
  -- declare antiquotation syntax
  let antiquotationBody := ⟨mkAntiquotNode `term (mkIdent `tautology) (isPseudoKind := true)⟩
  let antiquotationPattern := ⟨embedding.quote (embedding.antiquote antiquotationBody)⟩
  elabCommand (← `(macro_rules | `($antiquotationPattern) => `($antiquotationBody)))
  -- declare parentheses syntax
  let parenthesesKind ← elabSyntax
    (← `($[$doc:docComment]? syntax:max "(" $(← `(stx| $catId:ident)) ")" : $catId))
  let parenthesesPattern : Term := ⟨embedding.quote (mkNode parenthesesKind #[
    mkAtom "(", mkAntiquotNode catName (mkIdent `body) (isPseudoKind := true), mkAtom ")"])⟩
  let parenthesesBody : Term :=
    ⟨embedding.quote (mkAntiquotNode catName (mkIdent `body) (isPseudoKind := true))⟩
  elabCommand (← `(macro_rules | `($parenthesesPattern) => ``($parenthesesBody)))
  elabCommand (← mkParenthesizerTemplate doc catId catName parenthesesKind)

/-- Wrap all occurrences of the given `ident` nodes in antiquotations -/
private def mkMacroBody (vars : Array VarCapture) (stx : Syntax) : Syntax :=
  match stx with
  | `($id:ident) =>
    match vars.find? (fun var => var.name.getId == id.getId) with
    | some var =>
      let antiquoted := mkAntiquotNode id (kind := var.kind.getId ) (isPseudoKind := var.pseudo)
      match var.embedding with
      | some emb => emb.quote antiquoted
      | none => antiquoted
    | none => stx
  | _ => match stx with
    | Syntax.node i k args => Syntax.node i k (args.map (mkMacroBody vars))
    | stx => stx

private def classifyEmbeddedNotationItem (cat : Ident) (item : TSyntax ``embeddedNotationItem) :
    CommandElabM EmbeddedNotationItem := do
  match item.raw[0] with
  | `(identCatPrecItem| $name:ident:$parser:ident$[:$prec:prec]?) =>
      match (← liftTermElabM do Elab.Term.elabParserName? parser) with
      | some (.parser n _) =>
          match n with
          --Three exceptions as defined in MacroArgUtil.lean
          | ``Parser.ident => return .binder name (mkIdent `ident)  prec
          | ``Parser.Term.ident => return .binder name (mkIdent `ident) prec
          | ``Parser.strLit => return .binder name (mkIdent `str) prec
          | _ => return .binder name parser prec
      | some _ => return .binder name parser prec
      | _ => throwError "unknown parser declaration/category/alias `{parser}`"
  | `(identPrecItem| $id:ident$[:$prec:prec]?) =>
    match ← liftCoreM (Parser.resolveParserName id) with
    | [] => return .binder id cat prec
    | [resolution] =>
      let aliasInfo ← getParserAliasInfo id.getId.eraseMacroScopes
      let usesAlias := match resolution with
        | .alias _ => true
        | .parser name false => aliasInfo.declName == name
        | _ => false
      if usesAlias && aliasInfo.stackSz? == some 0 then
        return .unboundParser id prec
      else
        throwUnsupportedSyntax
    | _ => throwErrorAt id "ambiguous parser name '{id.getId}'"
  | stx =>
    if stx.isOfKind strLitKind then
      return .stringKind stx
    else if stx.isOfKind ``Lean.Parser.Syntax.unicodeAtom then
      return .unicodeKind stx
    else
      throwUnsupportedSyntax

private def EmbeddedNotationItem.toVarCapture (item : EmbeddedNotationItem) :
    CommandElabM (Option VarCapture) := do
  match item with
  | .binder name parser _ =>
    let pseudo :=
      match ← liftCoreM (Parser.resolveParserName parser) with
      | [.category _] => true
      | _ => false
    let env ← getEnv
    let emb? := (embeddingEnv.getState env).find? parser.getId
    return some ⟨name,parser,pseudo,emb?⟩
  | _ => return none

/-- Build the syntax item for the generated `syntax` declaration. -/
private def EmbeddedNotationItem.toSyntaxDef (item : EmbeddedNotationItem) :
    CommandElabM (TSyntax `stx) := do
  match item with
  | .binder _ parser prec => `(stx| $parser:ident$[:$prec]?)
  | .stringKind stx => liftMacroM <| expandNotationItemIntoSyntaxItem ⟨stx⟩
  | .unicodeKind stx => liftMacroM <| expandNotationItemIntoSyntaxItem ⟨stx⟩
  | .unboundParser parser prec => `(stx| $parser:ident$[:$prec]?)


private def EmbeddedNotationItem.toMacroPattern (item : EmbeddedNotationItem) :
    CommandElabM (Option Syntax) := do
  match item with
  | .binder name parser _ =>
    return mkAntiquotNode parser.getId name
  | .stringKind stx =>
    liftMacroM <| strLitToPattern stx
  | .unicodeKind stx =>
    if !stx[4].isNone then
      liftMacroM <| strLitToPattern stx[3]
    else
      liftMacroM <| strLitToPattern stx[1]
  | .unboundParser _ _ => return none

private def mkUnexpanderBody (vars : Array VarCapture)
    (stx : Syntax) : Syntax :=
  match stx with
  | `($id:ident) =>
    match vars.find? (fun var => var.name.getId == id.getId) with
    | some var =>
      match var.embedding with
      | some _ => mkAntiquotNode id (kind := `term ) (isPseudoKind := true)
      | none => mkAntiquotNode id (kind := var.kind.getId )
        (isPseudoKind := var.pseudo) (name := some var.kind.getId.toString)
    | none => stx
  | _ =>
    match stx with
    | .node info kind args => .node info kind ( args.map (mkUnexpanderBody vars))
    | _ => stx

private def EmbeddedNotationItem.toUnexpanderPattern
  (vars : Array VarCapture) (item : EmbeddedNotationItem)
    : CommandElabM (Option Syntax) := do
  match item with
  | .binder name parser _ =>
    match vars.find? (fun var => var.name.getId == name.getId) with
    | some var =>
      match var.embedding with
      | some emb =>
        let bodypos := if emb.quotationPrefix.isEmpty then 0 else 1
        let term ← `(antiquotationUnexpander $(quote var.kind.getId)
          $(quote emb.quotationKind) $(quote emb.antiquotationKind)
          $(quote emb.antiquotationPrefix) $(quote emb.antiquotationSuffix)
          $(quote bodypos) $(var.name):ident)
        return mkAntiquotNode var.kind.getId term (isPseudoKind := var.pseudo)
      | none => return mkAntiquotNode parser.getId name
    | none => return mkAntiquotNode parser.getId name
  | .stringKind stx =>
    liftMacroM <| strLitToPattern stx
  | .unicodeKind stx =>
    if !stx[4].isNone then
      liftMacroM <| strLitToPattern stx[3]
    else
      liftMacroM <| strLitToPattern stx[1]
  | .unboundParser _ _ => return none

/--
The elaboration for embedded notation command.
-/
@[command_elab embeddedNotation] def elabEmbeddedNotation : CommandElab := fun stx =>
  match stx with
  | `($[$doc:docComment]? $[@[$attrs,*]]? $attrKind:attrKind
      embedded_notation$[:$prec]? $[(name := $name)]? $[(priority := $prio)]?
      $items:embeddedNotationItem* : $cat => $rhs) => do
    match ← getEmbeddingSyntaxStructure cat with
    | some embedding =>
      let attrs := addInheritDocDefault rhs attrs
      let items ← items.mapM (classifyEmbeddedNotationItem cat)
      let vars ← items.filterMapM (fun item => item.toVarCapture)
      let syntaxDef ← items.mapM EmbeddedNotationItem.toSyntaxDef
      let syntaxTemplate ← `($[$doc:docComment]? $[@[$attrs,*]]? $attrKind:attrKind
        syntax$[:$prec]? $[(name := $name)]? $[(priority := $prio)]? $[$syntaxDef]* : $cat)
      let kind ← elabSyntax syntaxTemplate
      let macroPattern ← items.filterMapM EmbeddedNotationItem.toMacroPattern
      let macroPatterns : Term := ⟨embedding.quote (mkNode kind macroPattern)⟩
      let macroBody := mkMacroBody vars rhs.raw
      let rulesKind ← removeScopedAttribute attrKind
      let rules ← `($rulesKind:attrKind
        macro_rules | `($macroPatterns) => ``($({raw := macroBody})))
      if isLocalAttrKind attrKind then
        let opts := Term.Quotation.quotPrecheck.allowSectionVars.set (← getOptions) true
        withScope (fun scope => { scope with opts }) (elabCommand rules)
      else
        elabCommand rules
      let unexpanderPattern ← items.filterMapM (EmbeddedNotationItem.toUnexpanderPattern vars)
      let unexpanderPatterns : Term := ⟨embedding.quote (mkNode kind unexpanderPattern)⟩
      let unexpanderBody := mkUnexpanderBody vars rhs.raw
      addUnexpander attrKind unexpanderPatterns ⟨unexpanderBody⟩
    | none => throwErrorAt cat "unknown embedded category '{name}', use declare_embedded first"
  | _ => throwUnsupportedSyntax

/-- The analogue embedded version of `prefix` -/
def embeddedPrefix := leading_parser "embedded_prefix"
/-- The analogue embedded version of `infix` -/
def embeddedInfix := leading_parser "embedded_infix"
/-- The analogue embedded version of `infixl` -/
def embeddedInfixl := leading_parser "embedded_infixl"
/-- The analogue embedded version of `infixr` -/
def embeddedInfixr := leading_parser "embedded_infixr"
/-- The analogue embedded version of `postfix` -/
def embeddedPostfix := leading_parser "embedded_postfix"

/-- The syntax for mixfix -/
def embeddedMixfixKind :=
  embeddedPrefix <|> embeddedInfix <|> embeddedInfixl <|>
    embeddedInfixr <|> embeddedPostfix

/--
This is an analogue version of Lean default Mixfix.lean
-/
@[command_parser] def embeddedMixfix := leading_parser
  optional docComment >> optional attributes >> attrKind >> embeddedMixfixKind >>
  precedence >> optNamedName >> optNamedPrio >> ppSpace >> embeddedNotationItem >>
  atomic (" : " >> Parser.ident) >> darrow >> termParser

/--
The elaboration for mixfix definitions.
-/
@[macro embeddedMixfix] def expandEmbeddedMixfix : Macro := fun stx =>
  withAttrKindGlobal stx fun stx => do
    match stx with
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infixl:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec $op rhs:$prec1 : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec1 $op
        rhs:$prec1 : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infixr:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec1 $op
        rhs:$prec : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_prefix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op arg:$prec : $cat => $f arg)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_postfix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        arg:$prec $op : $cat => $f arg)
    | _ => Macro.throwUnsupported
where
  withAttrKindGlobal (stx : Syntax) (expand : Syntax → MacroM Syntax) : MacroM Syntax := do
    let attrKind := stx[2]
    let stx := stx.setArg 2 mkAttrKindGlobal
    let expanded ← expand stx
    return expanded.setArg 2 attrKind

end

end EmbeddedNotation
