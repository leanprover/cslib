<pre>
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
</pre>

# Crypto

This directory hosts **cryptographic definitions, primitives, protocol models, and related security metatheory**. Its scope includes both basic cryptographic notions and larger developments such as security protocols.

We aim at supporting both abstract security reasoning and concrete protocol developments, while making explicit the relations between them. To this end, this part of CSLib has very important relationships with [Languages](../Languages) and [Logics](../Logics), explained in the remainder.

## Principles

### Integration with languages

Whenever appropriate, cryptographic primitives should be developed so that they compose well with CSLib's [languages](../Languages) that offer a way to integrate a computational substrate. This is common, for example, in choreographic programming languages and many process calculi.

The aim is to build end-to-end models where cryptographic operations appear inside larger communicating or computational systems.

To this end, we expect to leverage the combination of `Crypto` and [Languages](../Languages) to define and formally reason about security protocols. CSLib's common semantics APIs connecting [Languages](../Languages) and [Logics](../Logics) should enable such reasoning.

## Security games

[`Negligible`](Negligible.lean) specializes Mathlib's `SuperpolynomialDecay` to nonnegative
real-valued bounds at natural security parameters, with zero, addition, multiplication, fixed
finite sums, eventual comparison, and polynomial-loss bounds. Changing finitely many values
preserves negligibility.

[`Experiment`](Experiment.lean) records the Boolean output distribution for a fixed adversary and
security parameter. Its success probability is the chance of returning true. The adversary's advantage
is the absolute difference of these probabilities in two experiments. The
[guessing example](../../CslibTests/Guessing.lean) proves that every independent guess of a
uniform `n`-bit string succeeds with probability `2⁻ⁿ`, which is negligible.

[`Experiment/Hybrid`](Experiment/Hybrid.lean) supplies hybrid arguments with polynomially many hops
for natural-number-indexed families used on the prefix `0, …, hops`. The sum bound, averaging, and
local-reduction theorems also have `_fin` companions for finite chains of `hops + 1` experiments;
the common-bound and asymptotic theorems (`advantage_hybrid_le`, `negligible_hybrid`, and
`Indistinguishable.hybrid`) are `ℕ`-indexed. Both averaging interfaces keep the sampling range
independent of the number of hops; unused indices reject in both mixtures, so applications can
sample a padded power-of-two range exactly with fair coins.
[`Experiment/Statistical`](Experiment/Statistical.lean) identifies Boolean advantage with statistical
distance, so a statistical approximation can be one hop of a computational argument.

## Pseudorandom generators

[`Primitives/PRG`](Primitives/PRG) formalizes Boneh and Shoup's Attack Game 3.1 using
PMFs. `Generator.Secure G Admissible ε` bounds the distinguishing advantage of every
admissible randomized test. `Family.SecureWithError` allows a parameter-dependent error bound;
`Family.Secure` requires negligible advantage separately for each admissible family, using
`Negligible` from [`Negligible`](Negligible.lean). A negligible error bound implies this
asymptotic notion.
The caller supplies `Admissible`; these definitions do not assert computational efficiency.
The seed and ideal distributions are explicit parameters, defaulting to uniform sampling on
finite types, so the same experiments apply to distributions on infinite types.

With uniform sampling, the range-membership adversary has advantage exactly `1 - |range G| / |Output|`, and hence
at least `1 - |Seed| / |Output|`. Any non-negligible lower bound on the image gap rules out
asymptotic security when the range-test family is admissible. The executable `rangeTest`
requires `DecidableEq Output`. Bitstring families eventually stretching by at least one bit
are consequently insecure against any class admitting this test, with both `Fin n → Bool`
and `BitVec n` versions and nonexistence corollaries. Zero-error security against all tests
is equivalent to matching the ideal distribution. With the defaults, this means exactly uniform
output. The identity generator is a nonexpanding example.

## Plans and notes

- We plan on developing applied calculi and logics for modelling and reasoning about security protocols.
- We plan on developing a comprehensive library of primitives and foundational protocols, together with their proofs of correctness.
- We plan on supporting downstream efforts on the development of secure digital infrastructures (including implementation of complex secure applications and systems).
