-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContactLimit
import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Weighted convergence of centred marked receiving rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The centred finite transfer converges to the plane shell with zero
marked contacts when the carry and Wick rows converge and the centred
torus shell satisfies its corner budget. -/
theorem nativePositionCenteredColumn_tendsto_of_noncontactComparison
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
    (x : ∀ L, Alg (irDim (packet7InitialRadius D) L)) (κ ρ : ℝ)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) :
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
    Tendsto (fun L => ∑' a, mass L a (centered L 1 a - plane 1 a)) l (𝓝 0) := by
  intro R T hR new l zeroContacts plane mass centered raw N hBudget hRaw
  have hContact := nativePositionColumn_contactMass_tendsto_zero_of_shellBudget
    labels D g w j U x κ ρ hB hBudget
  have hSum := hRaw.add hContact
  rw [add_zero] at hSum
  apply hSum.congr
  intro L
  have hCarry (i : I 1) (a : (nativePositionCarryTrim labels i).Branch) :
      centered L 1 (.carry i a) = raw L 1 (.carry i a) := rfl
  have hWick (r : ℕ) (p : NativePositionShellTuple I 1 r)
      (a : NativePositionWickBranch labels 1 p) :
      centered L 1 (.wick r p a.1.val a.1.property a.2) =
        raw L 1 (.wick r p a.1.val a.1.property a.2) := rfl
  have hPlaneZero (a : NativePositionLocalLabel 1) : plane 1 (.contact a) = 0 := by
    change VectorMeasure.dirac _ 0 = 0
    simp
  have hRawZero (a : NativePositionLocalLabel 1) : raw L 1 (.contact a) = 0 := by
    change VectorMeasure.dirac _ 0 = 0
    simp
  change _ + (∑' a : NativePositionLocalLabel 1, mass L (.contact a) (centered L 1 (.contact a))) = _
  rw [nativePositionShellLabel_tsum, nativePositionShellLabel_tsum (w := fun a =>
    mass L a (centered L 1 a - plane 1 a))]
  simp only [hCarry, hWick, hPlaneZero, hRawZero, sub_zero]
  rw [show (∑' a : NativePositionLocalLabel 1, mass L (.contact a) 0) = 0 by
    exact (tsum_congr fun a => by simp [mass, nativeJetMass]).trans tsum_zero]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
