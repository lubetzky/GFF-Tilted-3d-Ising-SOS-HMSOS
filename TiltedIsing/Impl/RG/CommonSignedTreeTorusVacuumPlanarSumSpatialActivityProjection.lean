-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledCentering
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import Mathlib.Tactic

/-! # The positive connected series retains the four labelled sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Coefficientwise summation in the two independently labelled slots. -/
theorem vacuumPlanarSpatial_labelledJet_hasSum
    {I : Type*} {B : Type*} [NormedRing B]
    (F : I → VacuumPlanarSpatialLabelledJet B) (b₀ b₁ b₂ b₁₂ : B)
    (h₀ : HasSum (fun i => (F i).fst.fst) b₀)
    (h₁ : HasSum (fun i => (F i).snd.fst) b₁)
    (h₂ : HasSum (fun i => (F i).fst.snd) b₂)
    (h₁₂ : HasSum (fun i => (F i).snd.snd) b₁₂) :
    HasSum F ⟨⟨b₀,b₂⟩,⟨b₁,b₁₂⟩⟩ := by
  have hu := (TrivSqZeroExt.hasSum_inl B h₀).add (TrivSqZeroExt.hasSum_inr B h₂)
  have hv := (TrivSqZeroExt.hasSum_inl B h₁).add (TrivSqZeroExt.hasSum_inr B h₁₂)
  have h := (TrivSqZeroExt.hasSum_inl (TrivSqZeroExt B B) hu).add
    (TrivSqZeroExt.hasSum_inr (TrivSqZeroExt B B) hv)
  have hValue (b c : B) : TrivSqZeroExt.inl b + TrivSqZeroExt.inr c = (⟨b,c⟩ : TrivSqZeroExt B B) :=
    TrivSqZeroExt.inl_fst_add_inr_snd_eq (⟨b,c⟩ : TrivSqZeroExt B B)
  have hValue' (b c : TrivSqZeroExt B B) : TrivSqZeroExt.inl b + TrivSqZeroExt.inr c =
      (⟨b,c⟩ : VacuumPlanarSpatialLabelledJet B) :=
    TrivSqZeroExt.inl_fst_add_inr_snd_eq (⟨b,c⟩ : VacuumPlanarSpatialLabelledJet B)
  let a : TrivSqZeroExt B B := TrivSqZeroExt.inl b₀ + TrivSqZeroExt.inr b₂
  let b : TrivSqZeroExt B B := TrivSqZeroExt.inl b₁ + TrivSqZeroExt.inr b₁₂
  have hlim : TrivSqZeroExt.inl a + TrivSqZeroExt.inr b =
      (⟨⟨b₀,b₂⟩,⟨b₁,b₁₂⟩⟩ : VacuumPlanarSpatialLabelledJet B) :=
    (hValue' a b).trans (congrArg₂ (fun u v : TrivSqZeroExt B B =>
      (⟨u,v⟩ : VacuumPlanarSpatialLabelledJet B)) (hValue b₀ b₂) (hValue b₁ b₁₂))
  exact (hlim ▸ h).congr_fun (fun i => by
      apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add])

/-- The activity coefficient of the formal centred logarithm equals the
two-source jet of the actual positive-degree coefficient. This is a
finite identity at the specified activity order. -/
theorem vacuumPlanarSpatial_labelledJet_centeredLogCoeff
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (E : B →L[ℂ] D) (π : D →ₐ[ℂ] D) (hπ : Continuous π)
    (f : A → B) (x u v : A) (hf : AnalyticAt ℂ f x) (n : ℕ) :
    let log (t : A) := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap (f t))
    let F := vacuumPlanarSpatial_labelledContinuousMap E
    let L := firstSourceOrdinaryLogSeries (firstSourceExternalMomentSeries F.toLinearMap
      (vacuumPlanarSpatial_labelledJet f x u v))
    let P := L - PowerSeries.map (vacuumPlanarSpatial_labelledAlgMap π).toRingHom L
    vacuumPlanarSpatial_labelledJet (fun t => log t n - π (log t n)) x u v = PowerSeries.coeff n P := by
  intro log F L P
  let πL : D →L[ℂ] D := ⟨π.toLinearMap,hπ⟩
  let pos : D →L[ℂ] D := ContinuousLinearMap.id ℂ D - πL
  have hA : AnalyticAt ℂ (fun t => log t n) x := vacuumPlanarSpatial_logOrder_analyticAt E hf n
  have hLog := vacuumPlanarSpatial_labelledJet_momentLogCoeff E f x u v hf n
  change vacuumPlanarSpatial_labelledJet (pos ∘ fun t => log t n) x u v = _
  rw [vacuumPlanarSpatial_labelledJet_map pos _ x u v hA, hLog]
  simp only [P, map_sub, PowerSeries.coeff_map, L, firstSourceOrdinaryLogSeries, PowerSeries.coeff_mk]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> rfl

end TiltedIsing.Impl.RG.Packet3

