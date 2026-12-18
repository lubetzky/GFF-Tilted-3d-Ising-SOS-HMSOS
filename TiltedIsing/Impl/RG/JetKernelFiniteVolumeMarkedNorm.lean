-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePeriodization
public import TiltedIsing.Impl.RG.InfraredTorusDistance
public import TiltedIsing.Impl.RG.JetKernelNormSummability
import Mathlib.Tactic

/-! # Quotient norm of periodized marked families

See the proof of Corollary 5.35 [`cor:infrared-torus`]; Lemma 5.36 [`lem:finite-size-source-kernels`]. Every member of a finite-norm
bulk family can be periodized in the torus-distance norm before summing
its absolute contribution. The same degree and derivative weights are
used on both sides.
-/

public section
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Remove the pinned zeroth entry of a planar row. -/
@[expose] def jetAnchoredTailEquiv (n : ℕ) :
    (Fin n → ℤ × ℤ) ≃ RGAnchoredPositionTuple n where
  toFun x := ⟨Fin.cons 0 x, rfl⟩
  invFun x := Fin.tail x.val
  left_inv _ := by simp
  right_inv x := Subtype.ext (by
    change Fin.cons 0 (Fin.tail x.val) = x.val
    calc
      _ = Fin.cons (x.val 0) (Fin.tail x.val) :=
        congrArg (fun a => Fin.cons a (Fin.tail x.val)) x.property.symm
      _ = _ := Fin.cons_self_tail x.val)

/-- The quotient of the position norm used by the planar jet chart. -/
@[expose] noncomputable def finiteVolumeJetDistance
    (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) : ℝ :=
  sInf {d : ℝ | ∃ x : ℤ × ℤ, (x : (ℤ × ℤ) ⧸ Γ) = q ∧ d = ‖rgIntegerDisplacement x‖}

/-- Quotient jet distances are nonnegative. -/
theorem finiteVolumeJetDistance_nonneg
    (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    0 ≤ finiteVolumeJetDistance Γ q := by
  apply Real.sInf_nonneg
  rintro d ⟨x, _, rfl⟩
  exact norm_nonneg _

/-- The norm of every lift bounds the quotient jet distance. -/
theorem finiteVolumeJetDistance_le_lift
    (Γ : AddSubgroup (ℤ × ℤ)) (x : ℤ × ℤ) :
    finiteVolumeJetDistance Γ (x : (ℤ × ℤ) ⧸ Γ) ≤ ‖rgIntegerDisplacement x‖ := by
  apply csInf_le
  · exact ⟨0, by rintro d ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  · exact ⟨x, rfl, rfl⟩

/-- Torus diameter of the full labelled tuple, including its root. -/
@[expose] noncomputable def finiteVolumeJetDiameter
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → (ℤ × ℤ) ⧸ Γ) : ℝ :=
  ↑(Finset.univ.sup fun ij : Fin n × Fin n =>
    Real.toNNReal (finiteVolumeJetDistance Γ (x ij.1 - x ij.2)))

/-- Quotient distances are bounded by the corresponding planar ones. -/
theorem finiteVolumeJetDiameter_le_lift
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → ℤ × ℤ) :
    finiteVolumeJetDiameter Γ (fun i => (x i : (ℤ × ℤ) ⧸ Γ)) ≤ jetPositionDiameter x := by
  unfold finiteVolumeJetDiameter jetPositionDiameter
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro ij _
  apply le_trans _ (Finset.le_sup (b := ij) (Finset.mem_univ _))
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (finiteVolumeJetDistance_nonneg _ _)]
  change finiteVolumeJetDistance Γ
    (QuotientAddGroup.mk' Γ (x ij.1) - QuotientAddGroup.mk' Γ (x ij.2)) ≤ _
  rw [← map_sub (QuotientAddGroup.mk' Γ)]
  exact finiteVolumeJetDistance_le_lift Γ _

/-- Dimensionless anchored coefficient norm on the torus. -/
@[expose] noncomputable def finiteVolumeJetRowNorm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (κ ρ s : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    ((Nat.factorial (n + 2) : ENNReal)⁻¹ *
      ∑' a : Fin (n + 2) → JetLeg,
        ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ,
          (s ^ jetWordOrder a *
            Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) *
              ‖K n a q‖))

private theorem periodizedRelativeRow_sector_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (τ : Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ i γ, ‖τ i γ‖ = 1) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ,
      (s ^ jetWordOrder a *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) *
          ‖K.periodizedRelativeRow Γ (n + 1) a τ q‖) ≤ K.sectorNorm κ s (n + 1) a := by
  classical
  let e := jetAnchoredTailEquiv (n + 1)
  let f := fun x : Fin (n + 1) → ℤ × ℤ => K.value (n + 2) a (Fin.cons 0 x)
  let W := fun x : Fin (n + 1) → ℤ × ℤ => s ^ jetWordOrder a * jetPositionWeight κ s (Fin.cons 0 x)
  let V := fun q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ =>
    s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))
  have hf : Summable (fun x => ‖f x‖) := by
    change Summable (fun x => ‖K.value (n + 2) a (e x).val‖)
    exact (e.summable_iff (f := fun z => ‖K.value (n + 2) a z.val‖)).mpr
      (hK.pinned_summable hκ hρ hs n a)
  let F : RGAnchoredPositionTuple (n + 1) → ℝ := fun z =>
    ‖K.value (n + 2) a z.val‖ * (s ^ jetWordOrder a * jetPositionWeight κ s z.val)
  have hF : Summable F := hK.weighted_summable hρ hs n a
  have hFe : Summable (F ∘ e) := e.summable_iff.mpr hF
  have hW : Summable (fun x => W x * ‖f x‖) :=
    hFe.congr (fun x => mul_comm ‖f x‖ (W x))
  have hV (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) : 0 ≤ V q :=
    mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le
  have hweight (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) (γ : Fin (n + 1) → Γ) :
      V q ≤ W (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q, γ)) := by
    let x := finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q, γ)
    have he : (fun i => ((Fin.cons 0 x : Fin (n + 2) → ℤ × ℤ) i : (ℤ × ℤ) ⧸ Γ)) =
        Fin.cons 0 q := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · change (x j : (ℤ × ℤ) ⧸ Γ) = q j
        exact infraredTorusImageEquiv_quotient Γ (q j) (γ j)
    have hd := finiteVolumeJetDiameter_le_lift Γ (Fin.cons 0 x)
    rw [he] at hd
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs.le)) hκ))
      (pow_nonneg hs.le _)
  change ENNReal.ofReal (∑ q, V q * ‖finiteVolumeRelativePeriodization Γ τ f q‖) ≤ _
  have hb := @finiteVolumeRelativePeriodization_weighted_l1_le
    (Fin (n + 1)) inferInstance inferInstance Γ ‹Fintype ((ℤ × ℤ) ⧸ Γ)›
    τ hτ f hf W V hV hweight hW
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  have hn (x : Fin (n + 1) → ℤ × ℤ) : 0 ≤ W x * ‖f x‖ :=
    mul_nonneg (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le) (norm_nonneg _)
  rw [ENNReal.ofReal_tsum_of_nonneg hn hW, K.sectorNorm_eq_at κ s (n + 1) a 0]
  simp only [add_zero]
  apply le_of_eq
  rw [← e.tsum_eq (fun z => ENNReal.ofReal (‖K.value (n + 2) a z.val‖ *
    (s ^ jetWordOrder a * jetPositionWeight κ s z.val)))]
  exact tsum_congr fun x => congrArg ENNReal.ofReal (mul_comm (W x) ‖f x‖)

/-- Every image row of an arbitrary admissible bulk endpoint is
absolutely summable. No first-step image identification is needed for
this construction of its finite quotient representative. -/
theorem JetKernel.periodizedRelativeRow_summable
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ))
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (τ : Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ i γ, ‖τ i γ‖ = 1) (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    Summable (fun γ : Fin (n + 1) → Γ =>
      ‖(∏ i, τ i (γ i)) *
        K.value (n + 2) a (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q, γ)))‖) := by
  let e := jetAnchoredTailEquiv (n + 1)
  let f (x : Fin (n + 1) → ℤ × ℤ) := ‖K.value (n + 2) a (Fin.cons 0 x)‖
  have hf : Summable f := by
    change Summable (fun x => ‖K.value (n + 2) a (e x).val‖)
    exact (e.summable_iff (f := fun z => ‖K.value (n + 2) a z.val‖)).mpr
      (hK.pinned_summable hκ hρ hs n a)
  have hi : Function.Injective (fun γ : Fin (n + 1) → Γ =>
      finiteVolumeRelativeImageEquiv Γ _ (q, γ)) :=
    by
      intro γ δ h
      have hpair := (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))).injective h
      exact congrArg Prod.snd hpair
  simpa only [norm_mul, norm_prod, hτ, Finset.prod_const_one, one_mul, Function.comp_def, f] using
    hf.comp_injective hi

/-- The quotient norm of a periodized kernel is bounded by its planar norm,
with its ordered factorial, scale powers and all derivative labels. -/
theorem JetKernel.periodizedRelativeRow_norm_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a i γ, ‖τ n a i γ‖ = 1) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    finiteVolumeJetRowNorm Γ (fun n a => K.periodizedRelativeRow Γ (n + 1) a (τ n a))
      κ ρ s ≤ K.normAt κ ρ s := by
  unfold finiteVolumeJetRowNorm JetKernel.normAt JetKernel.degreeNorm
  apply ENNReal.tsum_le_tsum
  intro n
  exact mul_le_mul_right (mul_le_mul_right (ENNReal.tsum_le_tsum fun a =>
    periodizedRelativeRow_sector_le K Γ n a (τ n a) (hτ n a) hκ hρ hs hK) _) _

/-- The termwise periodization estimate sums over any marked family
before signs can cancel. Every bulk bound uniform in the scale and
cutoffs thus holds for the periodized representatives in the quotient norm. -/
theorem finiteVolumePeriodizedMarkedFamily_norm_le
    {p : Fin 2 → ℝ × ℝ} {I : Type*} (K : I → JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a i γ, ‖τ n a i γ‖ = 1) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (B : ℝ≥0∞) (hBfinite : B < ⊤)
    (hB : (∑' t, (K t).normAt κ ρ s) ≤ B) :
    (∑' t, finiteVolumeJetRowNorm Γ
      (fun n a => (K t).periodizedRelativeRow Γ (n + 1) a (τ n a)) κ ρ s) ≤ B :=
  (ENNReal.tsum_le_tsum fun t =>
    (K t).periodizedRelativeRow_norm_le Γ τ hτ hκ hρ hs
      (((ENNReal.le_tsum t).trans hB).trans_lt hBfinite)).trans hB

end TiltedIsing.Impl.RG
