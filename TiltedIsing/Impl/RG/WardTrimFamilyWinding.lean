-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardNormalizedTrimWinding
import all TiltedIsing.Impl.Reference.PositionTorusTrimMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The finite Taylor branches preserve the uniform winding budget in
the outgoing normalized family mass. -/
theorem wardTrimFamily_windingMass_le (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
        (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
        (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
        (t r ρ : ℝ) [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)]
        (hr : 0 < r) (hρ : 0 ≤ ρ) (ζ : ℂ)
        (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
        [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
      (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U i).variation) < ⊤) →
      (∀ i, (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) < ⊤) →
      let s := r/2
      let price (i : I) := ‖ζ⁻¹^(f i/2)‖ₑ *
        ENNReal.ofReal (ρ^(f i) * (Real.sqrt s)^(f i) * s^(ordinaryJetOrder (dirs i)+m)/s^2)
      let A := nativePositionTrimFamily trim (nativePositionTrimGeometryT t r hr) ζ U
      let B := nativePositionTrimFamily trim nativePositionTrimGeometryP ζ V
      nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
        t κ ρ s s (fun b => (trim b.1).directions b.2) (A-B) ≤
        C * (∑' i, price i * ∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U i-V i).variation) +
        C * (ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t))) *
          ∑' i, price i * ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) := by
  classical
  obtain ⟨C, hC, hBound⟩ := wardTrim_scaledWinding_le κ κ' hκ hκ'
  refine ⟨8*C, ENNReal.mul_lt_top (by norm_num) hC, ?_⟩
  intro I f m dirs trim hSlots t r ρ _ _ _ hr hρ ζ U V _ _ hU hV s price A B
  let d (i : I) := ∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U i-V i).variation
  let v (i : I) := ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation
  let wind := ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t)))
  let row (i : I) (b : (trim i).Branch) :=
    nativeJetMass t κ ρ s s ((trim i).directions b) ((A-B) ⟨i,b⟩)
  have hBranch (i : I) (b : (trim i).Branch) :
      row i b ≤ price i * (C*d i+C*(wind*v i)) := by
    haveI := hSlots i
    obtain ⟨p, _, hp, h⟩ := hBound t r hr (trim i) b (U i) (V i) (hU i) (hV i)
    have hPower : ENNReal.ofReal (ρ^(f i) * (Real.sqrt s)^(f i) *
        s^(ordinaryJetOrder ((trim i).directions b)+m)/s^2) =
        ENNReal.ofReal (ρ^(f i) * (Real.sqrt s)^(f i) * s^(ordinaryJetOrder (dirs i)+m)/s^2) *
          ENNReal.ofReal (s^p) := by
      rw [hp, show ordinaryJetOrder (dirs i)+p+m = ordinaryJetOrder (dirs i)+m+p by omega,
        pow_add, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    let Δ := (trim i).measure (nativePositionTrimGeometryT t r hr) (U i) b -
      (trim i).measure nativePositionTrimGeometryP (V i) b
    have hRow : (A-B) ⟨i,b⟩ = (ζ⁻¹^(f i/2)) • Δ := by
      simp only [A, B, nativePositionTrimFamily, Pi.sub_apply, Δ, smul_sub]
    have hMass : row i b =
        price i * (ENNReal.ofReal (s^p) *
          ∫⁻ x, referenceUV_torusSteinerWeight (s*t) κ (s • x) ∂Δ.variation) := by
      dsimp only [row]
      rw [hRow, nativeJetMass_smul_eq, nativeJetMass, hPower]
      dsimp only [price]
      ac_rfl
    rw [hMass]
    exact mul_le_mul' le_rfl h
  have hSum (i : I) : (∑' b : (trim i).Branch, row i b) ≤
      8*price i*(C*d i+C*(wind*v i)) := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _b : (trim i).Branch, price i*(C*d i+C*(wind*v i)) :=
        Finset.sum_le_sum fun b _ => hBranch i b
      _ = (Fintype.card (trim i).Branch : ℝ≥0∞) * (price i*(C*d i+C*(wind*v i))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul' (by exact_mod_cast positionTorusTrim_branch_count (trim i)) le_rfl).trans_eq
        (mul_assoc _ _ _).symm
  unfold nativeJetFamilyMass
  rw [ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum hSum).trans_eq ?_
  have hDist (i : I) : 8*price i*(C*d i+C*(wind*v i)) =
      (8*C)*(price i*d i) + ((8*C)*wind)*(price i*v i) := by
    rw [mul_add]
    ac_rfl
  simp_rw [hDist]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    mul_assoc (8*C) wind (∑' i, price i*v i)]

end TiltedIsing.Impl.RG.Weak51.WardMerger
