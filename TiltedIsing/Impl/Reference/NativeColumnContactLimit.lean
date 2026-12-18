-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
import Mathlib.Tactic

/-! # Vanishing local mass after centering a transported marked column -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativePositionContactBlock_le_of_totalMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (mass : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 → ℝ≥0∞)
    (ε : ℝ≥0∞) :
    let N := ∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ b : NativePositionLocalLabel 1, l ≠ .contact b}, mass l.val
    N < ⊤ → (∑' l, mass l) ≤ (1 + ε) * N →
    (∑' b : NativePositionLocalLabel 1, mass (.contact b)) ≤ ε * N := by
  classical
  intro N hN hTotal
  let Noncontact := {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
    ∀ b : NativePositionLocalLabel 1, l ≠ .contact b}
  let embed : Noncontact ⊕ NativePositionLocalLabel 1 →
      NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 :=
    Sum.elim Subtype.val NativePositionShellLabel.contact
  have hInjective : Function.Injective embed := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y => exact (x.property y h).elim
    | inr x =>
      cases y with
      | inl y => exact (y.property x h.symm).elim
      | inr y => exact congrArg Sum.inr (NativePositionShellLabel.contact.inj h)
  have hSplit := (ENNReal.tsum_comp_le_tsum_of_injective hInjective mass).trans hTotal
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, add_mul, one_mul] at hSplit
  exact (ENNReal.add_le_add_iff_left hN.ne).mp hSplit

/-- At fixed observation depth the entire contact block of the finite
centred column has vanishing mass. The actual centred shell bound is
used at the corner ratio of the period; uniform boundedness of the
noncontact mass then pays for the shrinking mesh. -/
theorem nativePositionColumn_contactMass_tendsto_zero_of_shellBudget
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : ℝ → NativePositionWords labels)
    (x : ∀ L, Alg (irDim (packet7InitialRadius D) L)) (κ ρ : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ⊤) :
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let T (L : {L : ℝ // 0 < L}) := (packet7InitialRadius D/2)*L.val
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let ratio L := Real.pi / (T L * (R/2))
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let mass (L : {L : ℝ // 0 < L})
        (a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      haveI : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
      nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 a)
        (nativePositionColumnRowsT labels D g w j L.val (U L.val) (x L.val) 1 a)
    let N L := ∑' a : {a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ b : NativePositionLocalLabel 1, a ≠ .contact b}, mass L a.val
    let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
    (∀ᶠ L in l, N L ≤ B ∧ (∑' a, mass L a) ≤ (1 + ENNReal.ofReal (12 * ratio L)) * N L) →
    Tendsto (fun L => ∑' b : NativePositionLocalLabel 1, mass L (.contact b)) l (𝓝 0) := by
  intro R T hR ratio new mass N l hShell
  have hT : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (half_pos (packet7InitialRadius_pos D))).mpr tendsto_comap
  have hDen : Tendsto (fun L => T L * (R/2)) l atTop :=
    (tendsto_mul_const_atTop_of_pos (half_pos hR)).mpr hT
  have hRatio : Tendsto ratio l (𝓝 0) := by
    simpa only [ratio, div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hDen).const_mul Real.pi
  have hUpper : Tendsto (fun L => ENNReal.ofReal (12 * ratio L) * B) l (𝓝 0) := by
    have hErr : Tendsto (fun L => ENNReal.ofReal (12 * ratio L)) l (𝓝 0) := by
      change Tendsto (ENNReal.ofReal ∘ fun L => 12 * ratio L) l (𝓝 0)
      simpa only [mul_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (12 * 0)).comp (hRatio.const_mul 12)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hErr (Or.inr hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hShell] with L hL
  exact (nativePositionContactBlock_le_of_totalMass labels (mass L) _ (hL.1.trans_lt hB.lt_top)
    hL.2).trans (mul_le_mul' le_rfl hL.1)

end TiltedIsing.Impl.Reference.Packet7R1
