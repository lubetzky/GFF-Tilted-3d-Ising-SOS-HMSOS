-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledJet
import Mathlib.Analysis.Analytic.Constructions

/-! # Maps on the arbitrary-order labelled coefficient algebra -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology RightActions

noncomputable instance allWordLabelledJetNormedAlgebra (B : Type*)
    [NormedRing B] [NormedAlgebra ℂ B] (m : ℕ) :
    NormedAlgebra ℂ (AllWordLabelledJet B m) := by
  induction m with
  | zero => exact inferInstanceAs (NormedAlgebra ℂ B)
  | succ m ih =>
    letI allWordJetPreviousAlgebra : NormedAlgebra ℂ (AllWordLabelledJet B m) := ih
    exact inferInstanceAs (NormedAlgebra ℂ (TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m)))

instance allWordLabelledJetCompleteSpace (B : Type*) [NormedRing B] [CompleteSpace B]
    (m : ℕ) : CompleteSpace (AllWordLabelledJet B m) := by
  induction m with
  | zero => exact inferInstanceAs (CompleteSpace B)
  | succ m ih =>
    letI allWordJetPreviousComplete : CompleteSpace (AllWordLabelledJet B m) := ih
    exact inferInstanceAs (CompleteSpace (TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m)))

instance allWordLabelledJetNormOneClass (B : Type*) [NormedRing B] [NormOneClass B]
    (m : ℕ) : NormOneClass (AllWordLabelledJet B m) := by
  induction m with
  | zero => exact inferInstanceAs (NormOneClass B)
  | succ m ih =>
    letI allWordJetPreviousOne : NormOneClass (AllWordLabelledJet B m) := ih
    exact inferInstanceAs (NormOneClass (TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m)))

/-- A coefficientwise linear map on every labelled subset. -/
@[expose] noncomputable def allWordLabelledJetLinearMap
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (L : B →ₗ[ℂ] D) : (m : ℕ) → AllWordLabelledJet B m →ₗ[ℂ] AllWordLabelledJet D m
  | 0 => L
  | m+1 =>
    let F := allWordLabelledJetLinearMap L m
    { toFun := fun z => ⟨F z.fst,F z.snd⟩
      map_add' := fun z t => TrivSqZeroExt.ext (map_add F z.fst t.fst) (map_add F z.snd t.snd)
      map_smul' := fun a z => TrivSqZeroExt.ext (map_smul F a z.fst) (map_smul F a z.snd) }

/-- The labelled coefficient map is bounded by the original operator norm. -/
theorem allWordLabelledJetLinearMap_norm_le
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (L : B →L[ℂ] D) (m : ℕ) (z : AllWordLabelledJet B m) :
    ‖allWordLabelledJetLinearMap L.toLinearMap m z‖ ≤ ‖L‖ * ‖z‖ := by
  induction m with
  | zero => exact L.le_opNorm z
  | succ m ih =>
    let z' : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := z
    let t : TrivSqZeroExt (AllWordLabelledJet D m) (AllWordLabelledJet D m) :=
      ⟨allWordLabelledJetLinearMap L.toLinearMap m z'.fst, allWordLabelledJetLinearMap L.toLinearMap m z'.snd⟩
    change ‖t‖ ≤ ‖L‖ * ‖z'‖
    rw [TrivSqZeroExt.norm_def t,TrivSqZeroExt.norm_def z',mul_add]
    exact add_le_add (ih z.fst) (ih z.snd)

/-- Continuous evaluation uses the original operator norm bound. -/
@[expose] noncomputable def allWordLabelledJetContinuousMap
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (L : B →L[ℂ] D) (m : ℕ) : AllWordLabelledJet B m →L[ℂ] AllWordLabelledJet D m :=
  (allWordLabelledJetLinearMap L.toLinearMap m).mkContinuous ‖L‖
    (allWordLabelledJetLinearMap_norm_le L m)

/-- Exterior evaluation or a continuous linear readout commutes with
each labelled direction, including the full word. -/
theorem allWordLabelledJet_map
    {X B D : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormedRing D] [NormedAlgebra ℂ D]
    (L : B →L[ℂ] D) (x : X) (m : ℕ) (v : Fin m → X) (f : X → B)
    (hf : AnalyticAt ℂ f x) :
    allWordLabelledJet x m v (L ∘ f) =
      allWordLabelledJetContinuousMap L m (allWordLabelledJet x m v f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    let u := v (Fin.last m)
    let df (t : X) := fderiv ℂ f t u
    have hdf : AnalyticAt ℂ df x := ((ContinuousLinearMap.apply ℂ B u).analyticAt _).comp hf.fderiv
    have he : (fun t => fderiv ℂ (L ∘ f) t u) =ᶠ[𝓝 x] L ∘ df := by
      filter_upwards [hf.eventually_analyticAt] with t ht
      rw [(L.hasFDerivAt.comp t ht.differentiableAt.hasFDerivAt).fderiv]
      rfl
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v) f hf
    · exact (allWordLabelledJet_congr x m (Fin.init v) _ _ he).trans (ih (Fin.init v) df hdf)

/-- An algebra homomorphism acts independently on every labelled subset. -/
@[expose] noncomputable def allWordLabelledJetAlgebraMap
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (π : B →ₐ[ℂ] D) : (m : ℕ) → AllWordLabelledJet B m →ₐ[ℂ] AllWordLabelledJet D m
  | 0 => π
  | m+1 =>
    let F := allWordLabelledJetAlgebraMap π m
    { toFun := fun z => ⟨F z.fst,F z.snd⟩
      map_zero' := TrivSqZeroExt.ext (map_zero F) (map_zero F)
      map_add' := fun z t => TrivSqZeroExt.ext (map_add F z.fst t.fst) (map_add F z.snd t.snd)
      map_one' := TrivSqZeroExt.ext (map_one F) (map_zero F)
      map_mul' := fun z t => by
        apply TrivSqZeroExt.ext
        · exact map_mul F z.fst t.fst
        · change F (z.fst*t.snd + z.snd*t.fst) =
            F z.fst * F t.snd + F z.snd * F t.fst
          simp only [map_add, map_mul]
      commutes' := fun c => TrivSqZeroExt.ext (F.commutes c) (map_zero F) }

private theorem allWordLabelledJetAlgebraMap_eq_linearMap
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (π : B →ₐ[ℂ] D) (m : ℕ) (z : AllWordLabelledJet B m) :
    allWordLabelledJetAlgebraMap π m z = allWordLabelledJetLinearMap π.toLinearMap m z := by
  induction m with
  | zero => rfl
  | succ m ih => exact TrivSqZeroExt.ext (ih z.fst) (ih z.snd)

/-- Continuity of the coefficient map on the underlying algebra passes
to each finite labelled coefficient algebra. -/
theorem allWordLabelledJetAlgebraMap_continuous
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (π : B →ₐ[ℂ] D) (hπ : Continuous π) (m : ℕ) :
    Continuous (allWordLabelledJetAlgebraMap π m) := by
  let L : B →L[ℂ] D := ⟨π.toLinearMap,hπ⟩
  exact (allWordLabelledJetContinuousMap L m).continuous.congr
    (fun z => (allWordLabelledJetAlgebraMap_eq_linearMap π m z).symm)

/-- The lifted normalized moment map keeps the unit of the source algebra. -/
theorem allWordLabelledJetContinuousMap_one
    {B D : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (L : B →L[ℂ] D) (hL : L 1 = 1) (m : ℕ) :
    allWordLabelledJetContinuousMap L m 1 = 1 := by
  induction m with
  | zero => exact hL
  | succ m ih =>
    apply TrivSqZeroExt.ext
    · exact ih
    · exact (allWordLabelledJetContinuousMap L m).map_zero

/-- An algebra projection commutes with the labelled jet as a map of
source germs. -/
theorem allWordLabelledJet_mapAlgebra
    {X B D : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormedRing D] [NormedAlgebra ℂ D]
    (π : B →ₐ[ℂ] D) (hπ : Continuous π) (x : X) (m : ℕ) (v : Fin m → X)
    (f : X → B) (hf : AnalyticAt ℂ f x) :
    allWordLabelledJet x m v (π ∘ f) =
      allWordLabelledJetAlgebraMap π m (allWordLabelledJet x m v f) := by
  let L : B →L[ℂ] D := ⟨π.toLinearMap,hπ⟩
  exact (allWordLabelledJet_map L x m v f hf).trans
    (allWordLabelledJetAlgebraMap_eq_linearMap π m _).symm

/-- Augmentation into central scalar coefficients remains central after
all the labelled extensions. -/
theorem allWordLabelledJetAlgebraMap_central
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (π : B →ₐ[ℂ] B)
    (hπ : ∀ z t, Commute (π z) t) (m : ℕ) (z t : AllWordLabelledJet B m) :
    Commute (allWordLabelledJetAlgebraMap π m z) t := by
  induction m with
  | zero => exact hπ z t
  | succ m ih =>
    let F := allWordLabelledJetAlgebraMap π m
    apply TrivSqZeroExt.ext
    · exact (ih z.fst t.fst).eq
    · change F z.fst * t.snd + F z.snd * t.fst =
        t.fst * F z.snd + t.snd * F z.fst
      rw [(ih z.fst t.snd).eq, (ih z.snd t.fst).eq, add_comm]

end TiltedIsing.Impl.RG.Packet3

