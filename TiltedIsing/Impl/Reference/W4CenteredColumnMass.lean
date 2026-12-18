-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCenteredColumnLimit
public import TiltedIsing.Impl.Reference.NativeColumnIncomingComparison
import TiltedIsing.Impl.Reference.SquareChartSourceDegree

/-! # Centred marked columns in the calibrated depth-one comparison mass -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The marked corner budget gives convergence in the real-period family mass
after restoring the common incoming density on both tracks. -/
theorem nativePositionCenteredColumn_massAt_tendsto_of_noncontactComparison
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
    (x : ∀ L, Alg (irDim (packet7InitialRadius D) L)) (κ ρ : ℝ)
    (b₀ : ℂ) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let T (L : {L : ℝ // 0 < L}) := (packet7InitialRadius D/2)*L.val
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
    let zeroContacts : ∀ m, NativePositionLocalLabel m → ℂ := fun _ _ => 0
    let plane := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j V zeroContacts
    let mass (L : {L : ℝ // 0 < L})
        (a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1)
        (v : VectorMeasure ((Fin (new.degree 1 a) ⊕ Fin 1) → ℝ × ℝ) ℂ) :=
      haveI : Fact (0 < (R/2)*T L) :=
        ⟨mul_pos (half_pos hR) (mul_pos (half_pos (packet7InitialRadius_pos D)) L.property)⟩
      nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 a) v
    let centered (L : {L : ℝ // 0 < L}) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      nativePositionColumnRowsT labels D g w j L.val (U L.val) (x L.val)
    let raw (L : {L : ℝ // 0 < L}) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L.val (U L.val) zeroContacts
    let N L := ∑' a : {a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ b : NativePositionLocalLabel 1, a ≠ .contact b}, mass L a.val (centered L 1 a.val)
    (∀ᶠ L in l, N L ≤ B ∧
      (∑' a, mass L a (centered L 1 a)) ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T L * (R/2))))) * N L) →
    Tendsto (fun L => ∑' a, mass L a (raw L 1 a - plane 1 a)) l (𝓝 0) →
    let t (L : ℝ) := packet7InitialRadius D / 2 * L
    let torus (L : ℝ) := if hT : 0 < t L then
      haveI : Fact (0 < t L) := ⟨hT⟩
      haveI : Fact (0 < R * t L) := ⟨mul_pos hR hT⟩
      nativePositionColumnRowsT labels D g w j L (U L) (x L)
      else 0
    Tendsto (fun L => nativeJetFamilyMassAt (new.degree 1) (t L) κ ρ (R/2) (R/2)
      (new.directions 1) (b₀ • torus L 1 - b₀ • plane 1)) atTop (𝓝 0) := by
  intro R T hR new l zeroContacts plane mass centered raw N hBudget hRaw t torus
  have hc := nativePositionCenteredColumn_tendsto_of_noncontactComparison labels D g w j U V x
    κ ρ hB hBudget hRaw
  have hb := ENNReal.Tendsto.const_mul (a := ‖b₀‖ₑ) hc (Or.inr enorm_ne_top)
  rw [mul_zero] at hb
  apply nativeJetFamilyMassAt_tendsto_of_positivePeriods (new.degree 1) t κ ρ (R/2) (R/2)
    (fun L hL => mul_pos (half_pos hR) (mul_pos (half_pos (packet7InitialRadius_pos D)) hL))
    (new.directions 1)
  refine hb.congr ?_
  intro L
  have hT : 0 < t L.val := mul_pos (half_pos (packet7InitialRadius_pos D)) L.property
  have ht : torus L.val = centered L := by
    unfold torus
    rw [dite_eq_left hT]
  rw [ht, ← smul_sub]
  simp only [nativeJetFamilyMass, Pi.smul_apply, Pi.sub_apply, nativeJetMass_smul_eq,
    ENNReal.tsum_mul_left]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
