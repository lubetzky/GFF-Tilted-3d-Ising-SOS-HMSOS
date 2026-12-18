-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinarySector
public import TiltedIsing.Impl.RG.JetKernelOneStepWickAbsolute
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # Complete tested Wick rows for two fresh quartics -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal InnerProductSpace

/-- One Wick matching on the original occurrences with the ordered retained test. -/
@[expose] noncomputable def printedPreparedFreshBinaryWickRow
    (D : InfraredShellData) (j : ℕ) (h : Hist j) (w : Fin 2 → ℂ)
    (A : JetKernelOneStepColorDatum 2) {B : ℝ} (φ : JetLowFamily B A.external)
    (π : Equiv.Perm (Fin A.external)) (σ : Equiv.Perm (Fin A.pairs))
    (v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position) : ℂ :=
  let g := (chartTwoStartUnitCandidate D).pair h
  let K i := preparedParentPrintedQuarticKernel D j (w i)
  jetWickMatchingTerm A.family g.value (jetKernelOneStepMaskedInput A.family A.mask K) σ v *
    ∏ i : Fin A.external, φ.jetValue (π i)
      (v (Fin.natAdd (A.pairs + A.pairs) i)).1 (v (Fin.natAdd (A.pairs + A.pairs) i)).2

private theorem freshBinaryWick_pinnedMajorant (D : InfraredShellData) (j : ℕ)
    (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ ≤ 1 / 2) (w : Fin 2 → ℂ)
    (A : JetKernelOneStepColorDatum 2) :
    let pin : Fin A.external := ⟨0, by have hh := A.nonconstant; change 2 ≤ A.external at hh; omega⟩
    let K i := preparedParentPrintedQuarticKernel D j (w i)
    let g := (chartTwoStartUnitCandidate D).pair h
    ∃ T : ℝ, 0 < T ∧ (∀ u v, ‖g.value u v‖ ≤ T ^ 2) ∧
      Summable (fun v : {v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position //
        (v (Fin.natAdd (A.pairs + A.pairs) pin)).2 = 0} =>
        jetKernelOneStepCompleteMajorant A.family g.value
          (jetKernelOneStepMaskedInput A.family A.mask K) T (fun _ _ => 1) v.val) := by
  intro pin K g
  let C := chartTwoStartUnitCandidate D
  let s := infraredScale D j
  obtain ⟨c₁, cΓ, cap, _, _, hcap, hShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨S⟩ := hShell (κ := 0) le_rfl hcap.le hj h hz
  let ζ : ℂ := 1 + KernelChart.z h
  have hζ : ζ ≠ 0 := by
    intro he
    have hz' : KernelChart.z h = -1 := by
      change 1 + KernelChart.z h = 0 at he
      linear_combination he
    rw [hz', norm_neg, norm_one] at hz
    norm_num at hz
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  have hs := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [C.rescale_oldUnitPair h hζ] at hs
  let G : JetKernelTreeShellControl g 0 s (2 * c₁) (2 * cΓ) := by
    simp only [zero_mul] at hs
    exact hs
  letI := G.normedGroup
  letI := G.innerSpace
  let b (ℓ : JetLeg) := Real.sqrt (2 * cΓ * s) * s ^ ℓ.2.order
  let T := 1 + ∑ ℓ, b ℓ
  have hb (ℓ) : 0 ≤ b ℓ := by
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  have hT : 0 < T := by
    have hsum : 0 ≤ ∑ ℓ : JetLeg, b ℓ := Finset.sum_nonneg (fun ℓ _ => hb ℓ)
    exact add_pos_of_pos_of_nonneg zero_lt_one hsum
  have hbT (ℓ) : b ℓ ≤ T := by
    have hh := Finset.single_le_sum (f := b) (fun ℓ _ => hb ℓ) (Finset.mem_univ ℓ)
    dsimp only [T]
    linarith
  have hcov (u v : JetLeg × Position) : ‖g.value u v‖ ≤ T ^ 2 := by
    rw [G.gram, sq]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul ((G.left_bound u).trans (hbT u.1))
      ((G.right_bound v).trans (hbT v.1)) (norm_nonneg _) hT.le
  obtain ⟨M, cap', _, hcap', hbnd⟩ := preparedParentPrintedQuarticKernel_normAt_le
  have hK (i : Fin 2) : (K i).FiniteAt 0 1 s :=
    (hbnd D j hj 0 1 hcap'.le (w i)).trans_lt ENNReal.ofReal_lt_top
  have hpin := jetWickPhysical_pinned_majorant_summable A g G.left G.right 0 1 s
    (2 * c₁) (2 * cΓ) T zero_lt_one le_rfl G.scale_pos G.line_pos.le G.gram_pos
    hT.le G.gram G.left_bound G.right_bound G.line_summable G.line_bound
    K hK
  exact ⟨T, hT, hcov, hpin⟩

private theorem freshBinaryWick_summable_of_pinned
    {m n N : ℕ} (hN : N = n + 2)
    (a : GaussianOccurrenceFamily (Fin 2) (m + m + N))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetKernelOneStepPairingData chartCellFermi)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin 2 → JetKernel chartCellFermi) (T : ℝ) (hT : 0 < T)
    (hcov : ∀ u v, ‖g.value u v‖ ≤ T ^ 2)
    {B : ℝ} (φ : JetLowFamily B N)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue (Fin.cast hN.symm 0) l x‖))
    (hpin : Summable (fun v : {v : Fin (m + m + N) → JetLeg × Position //
      (v (Fin.natAdd (m + m) (Fin.cast hN.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
          T (fun _ _ => 1) v.val))
    (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin m)) :
    Summable (fun v : Fin (m + m + N) → JetLeg × Position =>
      jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask K) σ v *
        ∏ j : Fin N, φ.jetValue (π j)
          (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2) := by
  subst N
  have hh := jetWickMatchingTerm_permutedLowForm_summable a heven g mask K σ T hT hcov φ
    (by intro l; simpa only [Fin.cast_eq_self] using hφ l) π.symm hpin
  apply hh.of_norm.congr
  intro v
  congr 1
  rw [← Equiv.prod_comp π]
  simp

private theorem freshBinaryWick_factorial (c W : ℂ) (hc : c ≠ 0) :
    (2 : ℂ)⁻¹ * (c⁻¹ * (c⁻¹ * (c / 24 ^ 2) * W)) =
      W / (2 * c * 24 ^ 2) := by
  field_simp

/-- Each Wick row of the actual positive-shell binary contraction is
absolutely summable on the full low test. The exterior factorial,
branch factorial and both complete-word factorials are explicit. -/
theorem printedPreparedFreshBinary_lowForm_eq_wickRows
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j)
    (hz : ‖KernelChart.z h‖ ≤ 1 / 2) (w : Fin 2 → ℂ)
    (d : ℕ) (S : PrintedPreparedFreshBinarySector d)
    {B : ℝ} (φ : JetLowFamily B (2 * d + 2)) (hφ : φ.SummableFirst) :
    let A := S.val
    let g := (chartTwoStartUnitCandidate D).pair h
    let K i := preparedParentPrintedQuarticKernel D j (w i)
    let ψ : JetLowFamily B A.external := fun i => φ (Fin.cast S.property.2 i)
    let row := printedPreparedFreshBinaryWickRow D j h w A ψ
    (∀ π σ, Summable (row π σ)) ∧
      ((JetKernel.oneStepColorContraction g 2 A K).smul
        (((2 : ℕ).factorial : ℂ)⁻¹)).lowForm (2 * d) φ =
        (A.family.wickSign / (2 * ((2 * d + 2).factorial : ℂ) * (24 : ℂ)^2)) *
          ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) *
            ∑ σ : Equiv.Perm (Fin A.pairs), ∑' v, row π σ v := by
  intro A g K ψ row
  let n := 2 * d
  have hA : A.external = n + 2 := S.property.2
  let heven (i : Fin 2) : Even (A.family.words i).length := (A.length i).symm ▸ A.even i
  have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hA.symm 0) l x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
  obtain ⟨T, hT, hcov, hpin⟩ := freshBinaryWick_pinnedMajorant D j hj h hz w A
  have hpin' :
      Summable (fun v : {v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position //
        (v (Fin.natAdd (A.pairs + A.pairs) (Fin.cast hA.symm 0))).2 = 0} =>
          jetKernelOneStepCompleteMajorant A.family g.value
            (jetKernelOneStepMaskedInput A.family A.mask K) T (fun _ _ => 1) v.val) := by
    have he : Fin.cast hA.symm 0 = (⟨0, by
      have hh := A.nonconstant
      change 2 ≤ A.external at hh
      omega⟩ : Fin A.external) := Fin.ext rfl
    rw [he]
    exact hpin
  have hF (π : Equiv.Perm (Fin A.external)) (σ : Equiv.Perm (Fin A.pairs)) :
      Summable (row π σ) :=
    freshBinaryWick_summable_of_pinned hA A.family heven g A.mask K T hT hcov ψ hψ hpin' π σ
  refine ⟨hF, ?_⟩
  have hW := jetWick_output_wick_sum hA A.family A.nonconstant heven g A.mask K T hT hcov ψ hψ hpin'
  have hback : (fun i => ψ (Fin.cast hA.symm i)) = φ := by funext i; simp [ψ]
  rw [hback] at hW
  have hlen (i : Fin 2) : (A.family.words i).length = 4 :=
    (A.length i).trans (by rw [congrFun S.property.1 i]; rfl)
  have hfac : jetKernelOneStepDatumNormalization A.family = ((n + 2).factorial : ℂ) / 24^2 := by
    change (A.external.factorial : ℂ) / ∏ i : Fin 2, ((A.family.words i).length.factorial : ℂ) =
      ((n + 2).factorial : ℂ) / 24^2
    rw [hA]
    norm_num [hlen, Fin.prod_univ_two]
  rw [JetKernel.lowForm_smul]
  change (((2 : ℕ).factorial : ℂ)⁻¹) *
    (JetKernel.oneStepMaskedContraction g A.family A.nonconstant heven A.mask K).lowForm n φ = _
  let c : ℂ := ((n + 2).factorial : ℕ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2))
  trans (↑((2 : ℕ).factorial) : ℂ)⁻¹ *
    (c⁻¹ * ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) *
      ((c⁻¹ * jetKernelOneStepDatumNormalization A.family * A.family.wickSign) *
        ∑ σ, ∑' v, row π σ v))
  · exact congrArg ((↑((2 : ℕ).factorial) : ℂ)⁻¹ * ·) hW
  rw [hfac]
  change (↑((2 : ℕ).factorial) : ℂ)⁻¹ *
    (c⁻¹ * ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) *
      ((c⁻¹ * (c / 24 ^ 2) * A.family.wickSign) * ∑ σ, ∑' v, row π σ v)) =
    (A.family.wickSign / (2 * c * 24 ^ 2)) * ∑ π : Equiv.Perm (Fin A.external),
      (Equiv.Perm.sign π : ℂ) * ∑ σ, ∑' v, row π σ v
  rw [show (↑((2 : ℕ).factorial) : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← freshBinaryWick_factorial c A.family.wickSign hc]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
