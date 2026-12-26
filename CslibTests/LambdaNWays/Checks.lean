/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/

import CslibTests.LambdaNWays.Certify
import CslibTests.LambdaNWays.Corpus.T1
import CslibTests.LambdaNWays.Corpus.T2
import CslibTests.LambdaNWays.Corpus.T3
import CslibTests.LambdaNWays.Corpus.T4
import CslibTests.LambdaNWays.Corpus.T5
import CslibTests.LambdaNWays.Corpus.T6
import CslibTests.LambdaNWays.Corpus.T7
import CslibTests.LambdaNWays.Corpus.Tests
import CslibTests.LambdaNWays.Corpus.Full
import CslibTests.LambdaNWays.Corpus.Full2
import CslibTests.LambdaNWays.Corpus.Id
import CslibTests.LambdaNWays.Corpus.Lazy
import CslibTests.LambdaNWays.Corpus.Capture10
import CslibTests.LambdaNWays.Corpus.Constructed10
import CslibTests.LambdaNWays.Corpus.Constructed20
import CslibTests.LambdaNWays.Corpus.Onesubst
import CslibTests.LambdaNWays.Corpus.Twosubst
import CslibTests.LambdaNWays.Corpus.Threesubst
import CslibTests.LambdaNWays.Corpus.Foursubst
import CslibTests.LambdaNWays.Corpus.Adjust
import CslibTests.LambdaNWays.Corpus.Adjustb
import CslibTests.LambdaNWays.Corpus.Regression1
import CslibTests.LambdaNWays.Corpus.Random
import CslibTests.LambdaNWays.Corpus.Random2
import CslibTests.LambdaNWays.Corpus.Random15
import CslibTests.LambdaNWays.Corpus.Random16
import CslibTests.LambdaNWays.Corpus.Random17
import CslibTests.LambdaNWays.Corpus.Random18
import CslibTests.LambdaNWays.Corpus.Random19
import CslibTests.LambdaNWays.Corpus.Random20
import CslibTests.LambdaNWays.Corpus.Random25
import CslibTests.LambdaNWays.Corpus.Random2519
import CslibTests.LambdaNWays.Corpus.Random2520
import CslibTests.LambdaNWays.Corpus.Random35
import CslibTests.LambdaNWays.Corpus.Lams100

/-! # Normal forms of the lambda-n-ways test corpus

One theorem per translated corpus file, by `certify_all` with `decide +kernel` evaluating
`check`, once for each contraction method. -/

namespace CslibTests.LambdaNWays

theorem t1_normalizes : Normalizes Corpus.t1 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem t2_normalizes : Normalizes Corpus.t2 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem t3_normalizes : Normalizes Corpus.t3 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem t4_normalizes : Normalizes Corpus.t4 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem t5_normalizes : Normalizes Corpus.t5 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem t6_normalizes : Normalizes Corpus.t6 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem t7_normalizes : Normalizes Corpus.t7 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem tests_normalizes : Normalizes Corpus.tests :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem full_normalizes : Normalizes Corpus.full :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem full_2_normalizes : Normalizes Corpus.«full-2» :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem id_normalizes : Normalizes Corpus.id :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem lazy_normalizes : Normalizes Corpus.lazy :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem capture10_normalizes : Normalizes Corpus.capture10 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem constructed10_normalizes : Normalizes Corpus.constructed10 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem constructed20_normalizes : Normalizes Corpus.constructed20 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem onesubst_normalizes : Normalizes Corpus.onesubst :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem twosubst_normalizes : Normalizes Corpus.twosubst :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem threesubst_normalizes : Normalizes Corpus.threesubst :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem foursubst_normalizes : Normalizes Corpus.foursubst :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem adjust_normalizes : Normalizes Corpus.adjust :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem adjustb_normalizes : Normalizes Corpus.adjustb :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem regression1_normalizes : Normalizes Corpus.regression1 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random_normalizes : Normalizes Corpus.random :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random2_normalizes : Normalizes Corpus.random2 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random15_normalizes : Normalizes Corpus.random15 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random16_normalizes : Normalizes Corpus.random16 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random17_normalizes : Normalizes Corpus.random17 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random18_normalizes : Normalizes Corpus.random18 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random19_normalizes : Normalizes Corpus.random19 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random20_normalizes : Normalizes Corpus.random20 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random25_normalizes : Normalizes Corpus.random25 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random25_19_normalizes : Normalizes Corpus.«random25-19» :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random25_20_normalizes : Normalizes Corpus.«random25-20» :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem random35_normalizes : Normalizes Corpus.random35 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

theorem lams100_normalizes : Normalizes Corpus.lams100 :=
  certify_all (fuel := 100000) fun c => by cases c <;> decide +kernel

end CslibTests.LambdaNWays
