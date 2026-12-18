-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionAllInputSizeProfile
import Mathlib.Tactic

/-! # Convert a differently scaled tuple pin to a native history profile -/

public section

open Classical
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

/-- A row estimate may use an external-column scale larger than the scale available in the
activity estimate. Restricting the tuple sum to the emitted degree transfers the ratio into the
degree profile without increasing the activity rate. -/
theorem uvSectionNativeHistoryAbsoluteSizeProfile_le_of_twoScaleRowEstimate_and_allInputTuplePin
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff)
    (r η Arow t : ℝ) (B : ℕ → ℝ)
    (hArow : 0 < Arow) (ht : 0 < t)
    (hRow : ∀ {k n : ℕ} (i : Fin (n+2)) (h : UVNativeFieldHistory T k)
      (e : n+2 = physicalT3OuterEmittedDegree h.val),
      uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h ≤
        ENNReal.ofReal
          (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
              (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
              ((uvFieldHistoryTupleEquiv T k h).2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
            (uvPinnedLegNorm G S O ix cut r
              ((uvFieldHistoryTupleEquiv T k h).2.emitter
                (Fin.cast ((uvFieldHistoryTupleEquiv_degree h).trans e.symm).symm i)).2 *
              Arow^(n+1))))
    (hTuplePin : ∀ n
      (slot : ∀ (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T]),
        (h : {h : UVNativeTupleHistory P // 0 < h.degree}) → Fin h.val.degree),
      (∑' k : ℕ, ∑' P : Fin (k+1) → TorusFirstTreesInput T J[T],
        ∑' h : {h : UVNativeTupleHistory P // 0 < h.degree},
          ((∏ l : Fin (k+1), ENNReal.ofReal
              (Real.exp (η * vacuumTorusInputSize (P l)))) *
            ENNReal.ofReal (t^h.val.degree)) *
            ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                (h.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
          ENNReal.ofReal
            (uvPinnedLegNorm G S O ix cut r (h.val.emitter (slot k P h)).2)) ≤
        ENNReal.ofReal (t * B n)) :
    ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i j.2) ≤
        ENNReal.ofReal (B n * (Arow / t)^(n+1)) := by
  classical
  intro n i
  let FieldIndex := Σ k : ℕ, UVNativeFieldHistory T k
  let PinIndex := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesInput T J[T],
    {h : UVNativeTupleHistory P // 0 < h.degree}
  let PinnedDegreeIndex := {j : PinIndex // j.2.2.val.degree = n+2}
  let fieldMass (j : FieldIndex) :=
    (∏ l : Fin (j.1+1), ENNReal.ofReal
      (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
      uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i j.2
  let slot : ∀ k (P : Fin (k+1) → TorusFirstTreesInput T J[T]),
      (h : {h : UVNativeTupleHistory P // 0 < h.degree}) → Fin h.val.degree :=
    fun _ _ h => if hd : h.val.degree = n+2 then Fin.cast hd.symm i else ⟨0, h.property⟩
  let tupleMass (j : PinIndex) :=
    ((∏ l : Fin (j.1+1), ENNReal.ofReal
        (Real.exp (η * vacuumTorusInputSize (j.2.1 l)))) *
      ENNReal.ofReal (t^j.2.2.val.degree)) *
      ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
          (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
        (j.2.2.val.emitter (slot j.1 j.2.1 j.2.2)).2)
  have hpin : (∑' j : PinIndex, tupleMass j) ≤ ENNReal.ofReal (t * B n) := by
    simpa only [PinIndex, ENNReal.tsum_sigma', tupleMass] using hTuplePin n slot
  let active (j : FieldIndex) := physicalT3OuterEmittedDegree j.2.val = n+2
  have hzero (j : FieldIndex) (hj : ¬ active j) : fieldMass j = 0 := by
    have hrows : (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r j.2
          (fun l => (z l).1) (fun l => (z l).2)‖ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      by_cases hpin : (z i).2 = 0
      · simp only [hpin, ite_true]
        have hrow := uvNativeFieldHistoryRow_eq_zero_of_ne F β ξ hT G S O ix cut r
          j.2 (by intro he; exact hj he.symm) (fun l => (z l).1) (fun l => (z l).2)
        simp [hrow]
      · simp [hpin]
    simp [fieldMass, uvSectionNativeHistoryAbsolutePinnedMass, hrows]
  have hfiltered :
      (∑' j : FieldIndex, fieldMass j) =
        ∑' j : {j : FieldIndex // active j}, fieldMass j.val := by
    symm
    exact (tsum_subtype {j | active j} fieldMass).trans
      (tsum_congr fun j => by
        by_cases hj : active j <;> simp [Set.indicator, hj, hzero j])
  let carrier : {j : FieldIndex // active j} → PinnedDegreeIndex := fun j =>
    let q := uvFieldHistoryTupleEquiv T j.val.1 j.val.2
    ⟨⟨j.val.1, q.1, ⟨q.2, by
      have hdeg := uvFieldHistoryTupleEquiv_degree j.val.2
      rw [hdeg, j.property]
      omega⟩⟩, by
        have hdeg := uvFieldHistoryTupleEquiv_degree j.val.2
        rw [hdeg, j.property]⟩
  let back (j : PinnedDegreeIndex) : FieldIndex :=
    ⟨j.val.1, uvFieldHistoryOfTree j.val.2.2.val⟩
  have hback (j : {j : FieldIndex // active j}) : back (carrier j) = j.val := by
    rcases j with ⟨⟨k, h⟩, hp⟩
    dsimp only [back, carrier]
    exact Sigma.ext rfl (heq_of_eq ((uvFieldHistoryTupleEquiv T k).left_inv h))
  have hinj : Function.Injective carrier := by
    intro j₁ j₂ he
    apply Subtype.ext
    calc
      j₁.val = back (carrier j₁) := (hback j₁).symm
      _ = back (carrier j₂) := congrArg back he
      _ = j₂.val := hback j₂
  let ratio : ℝ := Arow / t
  let coefficient : ℝ := ratio^(n+1) / t
  have hratio : 0 ≤ ratio := div_nonneg hArow.le ht.le
  have hcoefficient : 0 ≤ coefficient := div_nonneg (pow_nonneg hratio _) ht.le
  have hmajor (j : {j : FieldIndex // active j}) :
      fieldMass j.val ≤ ENNReal.ofReal coefficient * tupleMass (carrier j) := by
    let k := j.val.1
    let h := j.val.2
    let q := uvFieldHistoryTupleEquiv T k h
    have hdegree : n+2 = physicalT3OuterEmittedDegree h.val := j.property.symm
    have htupleDegree : q.2.degree = n+2 := by
      rw [uvFieldHistoryTupleEquiv_degree, j.property]
    have hrow := hRow i h hdegree
    have hpowNat : Arow^(n+1) = coefficient * t^(n+2) := by
      dsimp [coefficient, ratio]
      calc
        Arow^(n+1) = (Arow / t)^(n+1) * t^(n+1) := by
          rw [div_pow]
          field_simp [ht.ne']
        _ = ((Arow / t)^(n+1) / t) * t^(n+2) := by
          have hpowT : t^(n+2) = t^(n+1) * t := by
            rw [show n+2 = (n+1)+1 by omega, pow_succ]
          rw [hpowT]
          field_simp [ht.ne']
    have hpow : Arow^(n+1) = coefficient * t^q.2.degree := by
      rw [htupleDegree]
      exact hpowNat
    have hnorm : 0 ≤ uvPinnedLegNorm G S O ix cut r
        (q.2.emitter (Fin.cast htupleDegree.symm i)).2 :=
      uvPinnedLegNorm_nonneg G S O ix cut r _
    have hreal :
        ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
            (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
            (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
          (uvPinnedLegNorm G S O ix cut r
              (q.2.emitter (Fin.cast htupleDegree.symm i)).2 * Arow^(n+1)) =
        coefficient * (t^q.2.degree *
          (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
              (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
              (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
            uvPinnedLegNorm G S O ix cut r
              (q.2.emitter (Fin.cast htupleDegree.symm i)).2)) := by
      rw [hpow]
      ring
    have hRealENN :
        ENNReal.ofReal
          (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
              (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
              (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
            (uvPinnedLegNorm G S O ix cut r
                (q.2.emitter (Fin.cast htupleDegree.symm i)).2 * Arow^(n+1))) =
        ENNReal.ofReal coefficient *
          (ENNReal.ofReal (t^q.2.degree) *
            ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
            ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
              (q.2.emitter (Fin.cast htupleDegree.symm i)).2)) := by
      calc
        _ = ENNReal.ofReal
              (coefficient * (t^q.2.degree *
                (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                    (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
                  uvPinnedLegNorm G S O ix cut r
                    (q.2.emitter (Fin.cast htupleDegree.symm i)).2))) :=
          congrArg ENNReal.ofReal hreal
        _ = ENNReal.ofReal coefficient * ENNReal.ofReal
              (t^q.2.degree *
                (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                    (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
                  uvPinnedLegNorm G S O ix cut r
                    (q.2.emitter (Fin.cast htupleDegree.symm i)).2)) :=
          ENNReal.ofReal_mul hcoefficient
        _ = ENNReal.ofReal coefficient *
              (ENNReal.ofReal (t^q.2.degree) * ENNReal.ofReal
                (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                    (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
                  uvPinnedLegNorm G S O ix cut r
                    (q.2.emitter (Fin.cast htupleDegree.symm i)).2)) := by
          rw [ENNReal.ofReal_mul (pow_nonneg ht.le _)]
        _ = ENNReal.ofReal coefficient *
              (ENNReal.ofReal (t^q.2.degree) *
                (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                    (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
                  ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
                    (q.2.emitter (Fin.cast htupleDegree.symm i)).2))) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
        _ = _ := by
          exact congrArg (fun x : ENNReal => ENNReal.ofReal coefficient * x)
            (mul_assoc _ _ _).symm
    have htupleSize :
        (∏ l : Fin (k+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (h.val.1 l)))) =
        (∏ l : Fin (k+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (q.1 l)))) := by
      congr 1
    have hqpos : 0 < q.2.degree := by rw [htupleDegree]; omega
    let qh : {h : UVNativeTupleHistory q.1 // 0 < h.degree} := ⟨q.2, hqpos⟩
    have hcarrier : carrier j = ⟨⟨k, q.1, qh⟩, by
        change q.2.degree = n+2
        exact htupleDegree⟩ := by rfl
    let w : ENNReal := ∏ l : Fin (k+1), ENNReal.ofReal
      (Real.exp (η * vacuumTorusInputSize (q.1 l)))
    have hTupleMass :
        tupleMass (carrier j) =
          (w * ENNReal.ofReal (t^q.2.degree)) *
            ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
            ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
              (q.2.emitter (Fin.cast htupleDegree.symm i)).2) := by
      rw [hcarrier]
      dsimp only [tupleMass, w]
      have hslot : slot k q.1 qh = Fin.cast htupleDegree.symm i := by
        dsimp only [slot]
        rw [dite_eq_left htupleDegree]
      rw [hslot]
    dsimp only [fieldMass]
    rw [htupleSize]
    calc
      _ ≤ (∏ l : Fin (k+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (q.1 l)))) *
          (ENNReal.ofReal coefficient *
            (ENNReal.ofReal (t^q.2.degree) *
              ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                  (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                  (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                  (q.2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
              ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
                (q.2.emitter (Fin.cast htupleDegree.symm i)).2))) :=
          mul_le_mul' le_rfl (by rw [← hRealENN]; exact hrow)
      _ = ENNReal.ofReal coefficient * tupleMass (carrier j) := by
          rw [hTupleMass]
          dsimp [w]
          ac_rfl
  have hfilteredBound :
      (∑' j : {j : FieldIndex // active j}, fieldMass j.val) ≤
        ENNReal.ofReal (B n * ratio^(n+1)) := by
    calc
      _ ≤ ∑' j : {j : FieldIndex // active j},
            ENNReal.ofReal coefficient * tupleMass (carrier j) :=
          ENNReal.tsum_le_tsum hmajor
      _ = ENNReal.ofReal coefficient *
            ∑' j : {j : FieldIndex // active j}, tupleMass (carrier j) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal coefficient *
            ∑' j : PinnedDegreeIndex, tupleMass j.val :=
          mul_le_mul' le_rfl
            (ENNReal.tsum_comp_le_tsum_of_injective hinj
              (fun j : PinnedDegreeIndex => tupleMass j.val))
      _ ≤ ENNReal.ofReal coefficient * (∑' j : PinIndex, tupleMass j) :=
          mul_le_mul' le_rfl
            (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective tupleMass)
      _ ≤ ENNReal.ofReal coefficient * ENNReal.ofReal (t * B n) :=
          mul_le_mul' le_rfl hpin
      _ = ENNReal.ofReal (B n * ratio^(n+1)) := by
          rw [← ENNReal.ofReal_mul hcoefficient]
          apply congrArg ENNReal.ofReal
          dsimp [coefficient, ratio]
          field_simp [ht.ne']
  change (∑' j : FieldIndex, fieldMass j) ≤
    ENNReal.ofReal (B n * ratio^(n+1))
  calc
    _ = ∑' j : {j : FieldIndex // active j}, fieldMass j.val := hfiltered
    _ ≤ ENNReal.ofReal (B n * ratio^(n+1)) := hfilteredBound

end TiltedIsing.Impl.RG.Packet3
