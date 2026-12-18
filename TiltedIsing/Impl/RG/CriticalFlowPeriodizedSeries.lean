-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFClassReadout
import TiltedIsing.Impl.RG.CriticalFlowSelectedReadoutTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAlternating
public import TiltedIsing.Impl.RG.JetKernelSeries
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # Normal sums of periodized bulk rows

Periodization commutes with the signed canonical kernel series.
Taking a finite momentum probe after the sum uses this same chart.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem finiteVolumeBBF_jointPinnedSummable {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun v : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K v.1).value (n + 2) a v.2.val‖) := by
  let c := ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2))
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
    (mul_pos (pow_pos hρ _) (Real.rpow_pos_of_pos hs _)))
  have hd : (∑' i, (K i).degreeNorm κ s n) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right _ hc
    rw [← ENNReal.tsum_mul_left]
    exact ((ENNReal.tsum_le_tsum fun i => ENNReal.le_tsum
      (f := fun j : ℕ => ENNReal.ofReal (ρ ^ (j + 2) * s ^ ((j + 2 : ℝ) / 2 - 2)) *
        (K i).degreeNorm κ s j) n).trans_lt hK).ne
  let f : I × RGAnchoredPositionTuple (n + 1) → ℝ :=
    fun v => ‖(K v.1).value (n + 2) a v.2.val‖
  have hcoeff (i : I) :
      ENNReal.ofReal (s ^ jetWordOrder a) * (∑' z, ENNReal.ofReal (f (i, z))) ≤
        (K i).sectorNorm κ s (n + 1) a := by
    rw [(K i).sectorNorm_eq_at κ s (n + 1) a 0, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro z
    rw [← ENNReal.ofReal_mul (pow_nonneg hs.le _)]
    simp only [add_zero]
    apply ENNReal.ofReal_le_ofReal
    unfold f jetPositionWeight
    nlinarith [mul_nonneg
      (mul_nonneg (pow_nonneg hs.le (jetWordOrder a)) (norm_nonneg ((K i).value _ a z.val)))
      (sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ κ * Real.sqrt (s * jetPositionDiameter z.val))))]
  have hs' : (∑' v, ENNReal.ofReal (f v)) < ⊤ := by
    let w := ENNReal.ofReal (s ^ jetWordOrder a) * ((n + 2).factorial : ENNReal)⁻¹
    have hw : w ≠ 0 := mul_ne_zero
      (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hs _))) (by simp)
    apply ENNReal.lt_top_of_mul_ne_top_right _ hw
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine ((ENNReal.tsum_le_tsum fun i => ?_).trans_lt hd).ne
    calc
      w * (∑' z, ENNReal.ofReal (f (i, z))) ≤
          ((n + 2).factorial : ENNReal)⁻¹ * (K i).sectorNorm κ s (n + 1) a := by
        rw [show w = ((n + 2).factorial : ENNReal)⁻¹ * ENNReal.ofReal (s ^ jetWordOrder a)
          from mul_comm _ _, mul_assoc]
        gcongr
        exact hcoeff i
      _ ≤ (K i).degreeNorm κ s n := by
        unfold JetKernel.degreeNorm
        exact mul_le_mul_right (ENNReal.le_tsum a) _
  simpa only [f, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hs'.ne

private theorem finiteVolumeBBF_tsum_twistedRows {I A B : Type*}
    (f : I → A → ℂ) (e : B → A) (he : Function.Injective e)
    (χ : B → ℂ) (hχ : ∀ b, ‖χ b‖ = 1)
    (hf : Summable (fun v : I × A => ‖f v.1 v.2‖)) :
    (∑' b, χ b * (∑' i, f i (e b))) = ∑' i, ∑' b, χ b * f i (e b) := by
  let g (i : I) (b : B) := χ b * f i (e b)
  have hp : Summable (fun v : I × B => ‖f v.1 (e v.2)‖) :=
    hf.comp_injective (Function.Injective.prodMap Function.injective_id he)
  have hg : Summable (fun v : I × B => ‖g v.1 v.2‖) := by
    simpa only [g, norm_mul, hχ, one_mul] using hp
  have hmul (b : B) : χ b * (∑' i, f i (e b)) = ∑' i, g i b :=
    (tsum_mul_left (a := χ b) (f := fun i : I => f i (e b))).symm
  rw [tsum_congr hmul]
  have hs : Summable (fun v : I × B => g v.1 v.2) := hg.of_norm
  exact Summable.tsum_comm (f := g) hs

/-- Absolute convergence in the bulk chart lets an external image sum
pass through the signed series at every decoded coefficient. -/
theorem JetKernel.periodizedRelativeRow_tsum {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ))
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ])
    (τ : Fin (n + 1) → AddChar Γ ℂ) (hτ : ∀ j γ, ‖τ j γ‖ = 1) :
    (JetKernel.tsum K).periodizedRelativeRow Γ (n + 1) a τ x =
      ∑' i, (K i).periodizedRelativeRow Γ (n + 1) a τ x := by
  let e : (Fin (n + 1) → Γ) → RGAnchoredPositionTuple (n + 1) :=
    fun γ => jetAnchoredTailEquiv (n + 1) (finiteVolumeRelativeImageEquiv Γ _ (x, γ))
  have he : Function.Injective e := fun γ δ h =>
    congrArg Prod.snd ((finiteVolumeRelativeImageEquiv Γ _).injective
      ((jetAnchoredTailEquiv _).injective h))
  let f (i : I) (z : RGAnchoredPositionTuple (n + 1)) := (K i).value (n + 2) a z.val
  let χ (γ : Fin (n + 1) → Γ) := ∏ j, τ j (γ j)
  have hχ (γ) : ‖χ γ‖ = 1 := by simp only [χ, norm_prod, hτ, Finset.prod_const_one]
  exact finiteVolumeBBF_tsum_twistedRows f e he χ hχ
    (finiteVolumeBBF_jointPinnedSummable K κ ρ s hκ hρ hs hK n a)

/-- Summing weighted selected representatives and then reading the
quotient chart agrees with periodizing their signed kernel sum. -/
theorem JetKernel.periodizedChart_tsum {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a j γ, ‖τ n a j γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤) :
    let hfinite (i : I) : (K i).FiniteAt κ ρ s :=
      (ENNReal.le_tsum i).trans_lt hK
    let hsum : (JetKernel.tsum K).FiniteAt κ ρ s :=
      (JetKernel.tsum_normAt_le K κ ρ s).trans_lt hK
    let P (i : I) := (K i).periodizedChart Γ τ hτ κ ρ s hκ hρ hs (hfinite i)
    Summable P ∧ (JetKernel.tsum K).periodizedChart Γ τ hτ κ ρ s hκ hρ hs hsum =
      ∑' i, P i := by
  intro hfinite hsum P
  have hP : Summable P := by
    apply Summable.of_norm
    have hp : (∑' i, ENNReal.ofReal ‖P i‖) < ⊤ :=
      (ENNReal.tsum_le_tsum fun i =>
        ((K i).periodizedChart_norm_le Γ τ hτ κ ρ s hκ hρ hs (hfinite i)).2).trans_lt hK
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hp.ne
  refine ⟨hP, ?_⟩
  apply lp.ext
  funext i
  have : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  change _ = lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 i (∑' j, P j)
  rw [(lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 i).map_tsum hP]
  obtain ⟨n, a, x⟩ := i
  let W : ℂ := finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩
  change W * (JetKernel.tsum K).periodizedRelativeRow Γ (n + 1) a (τ n a) x =
    ∑' i, W * (K i).periodizedRelativeRow Γ (n + 1) a (τ n a) x
  rw [tsum_mul_left, JetKernel.periodizedRelativeRow_tsum K Γ κ ρ s hκ hρ hs hK _ _ _ _ (hτ n a)]

/-- A finite momentum or exterior coefficient readout of the signed
periodized chart is the corresponding sum of readouts. -/
theorem JetKernel.periodizedChart_readout_tsum {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a j γ, ‖τ n a j γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤) (read : FiniteVolumeJetChart Γ →L[ℂ] ℂ) :
    let hfinite (i : I) : (K i).FiniteAt κ ρ s :=
      (ENNReal.le_tsum i).trans_lt hK
    let hsum : (JetKernel.tsum K).FiniteAt κ ρ s :=
      (JetKernel.tsum_normAt_le K κ ρ s).trans_lt hK
    read ((JetKernel.tsum K).periodizedChart Γ τ hτ κ ρ s hκ hρ hs hsum) =
      ∑' i, read ((K i).periodizedChart Γ τ hτ κ ρ s hκ hρ hs (hfinite i)) := by
  intro hfinite hsum
  have h := JetKernel.periodizedChart_tsum K Γ τ hτ κ ρ s hκ hρ hs hK
  rw [h.2, read.map_tsum h.1]

/-- Read one canonical perturbative order as degree vectors followed
by the finite retained-selection and color sum. The terms are periodized
after their physical normalization and exterior projection. -/
theorem finiteVolumeBBF_canonicalOrder_readout_tsum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (V : Fin (r + 1) → JetKernel p)
    (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a j γ, ‖τ n a j γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (read : FiniteVolumeJetChart Γ →L[ℂ] ℂ) :
    let A := JetKernelOneStepColorDatum (r + 1)
    let E := jetKernelOneStepCanonicalEquiv (Nat.succ_pos r)
    let K (a : A) := ((JetKernel.oneStepColorContraction g (r + 1) a V).smul
      (((r + 1).factorial : ℂ)⁻¹)).normalize ζ
    ∀ hK : (∑' a, (K a).normAt κ ρ s) < ⊤,
    let Q := (JetKernel.tsum K).periodizedChart Γ τ hτ κ ρ s hκ hρ hs
      ((JetKernel.tsum_normAt_le K κ ρ s).trans_lt hK)
    let P (a : A) := (K a).periodizedChart Γ τ hτ κ ρ s hκ hρ hs
      ((ENNReal.le_tsum a).trans_lt hK)
    read Q = ∑' d : Fin (r + 1) → ℕ,
      ∑ b : Σ (e : {e // e ∈ jetKernelOneStepRetainedBox d})
        (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
          JetKernelOneStepColorFiber d e.val S,
        read (P (E.symm ⟨d, b⟩)) := by
  intro A E K hK Q P
  have h := JetKernel.periodizedChart_tsum K Γ τ hτ κ ρ s hκ hρ hs hK
  let f (a : A) := read (P a)
  have hf : Summable f := (h.1.hasSum.map read read.continuous).summable
  have hf' : Summable (f ∘ E.symm) := hf.comp_injective E.symm.injective
  change read Q = _
  rw [show Q = ∑' a, P a from h.2, read.map_tsum h.1]
  change (∑' a, f a) = _
  calc
    _ = ∑' y, f (E.symm y) := (E.symm.tsum_eq f).symm
    _ = ∑' d : Fin (r + 1) → ℕ, ∑' b : Σ (e : {e // e ∈ jetKernelOneStepRetainedBox d})
        (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
          JetKernelOneStepColorFiber d e.val S, f (E.symm ⟨d, b⟩) := hf'.tsum_sigma
    _ = _ := tsum_congr (fun _ => tsum_fintype _)

/-- The physical twisted image sum commutes with the exterior
projection. Translation is required in the periodic gauge, where a
permutation can reanchor the row without changing the coefficient. -/
theorem finiteVolumeBBFAlternatingRow_eq_twistedPeriodization
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {n : ℕ}
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → ℤ × ℤ) → ℂ) :
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → ℤ × ℤ) :=
      (∏ j, χ (a j) (z j)) * F a z
    let R (J : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → ℤ × ℤ) → ℂ)
        (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :=
      finiteVolumeRelativePeriodization Γ
        (fun j => (χ (a j.succ)).compAddMonoidHom Γ.subtype)
        (fun z => J a (Fin.cons 0 z)) x
    (∀ a z t, G a (fun i => z i + t) = G a z) →
    (∀ a (x : Fin (n + 1) → Q[Γ]),
      Summable (fun z : {z : Fin (n + 1) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} =>
        G a (Fin.cons 0 z.val))) →
    ∀ a x, finiteVolumeBBFAlternatingRow Γ τ (R F) a x =
      R (jetKernelOneStepAlternating F) a x := by
  intro χ G R ht hs a x
  let Y (x : Fin (n + 1) → Q[Γ]) :=
    {z : Fin (n + 1) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}
  let P (x : Fin (n + 1) → Q[Γ]) :=
    {z : Fin (n + 2) → ℤ × ℤ // z 0 = 0 ∧ ∀ j, (z j : Q[Γ]) = Fin.cons (α := fun _ => Q[Γ]) 0 x j}
  let E (x : Fin (n + 1) → Q[Γ]) : Y x ≃ P x :=
    { toFun := fun z => ⟨Fin.cons 0 z.val, rfl, Fin.cases
        rfl (fun j => z.property j)⟩
      invFun := fun z => ⟨Fin.tail z.val, fun j => z.property.2 j.succ⟩
      left_inv := fun z => Subtype.ext (by
        change Fin.tail (Fin.cons (α := fun _ => ℤ × ℤ) 0 z.val) = z.val
        exact Fin.tail_cons (α := fun _ => ℤ × ℤ) 0 z.val)
      right_inv := fun z => Subtype.ext (by
        change Fin.cons 0 (Fin.tail z.val) = z.val
        exact (congrArg (fun u => Fin.cons u (Fin.tail z.val)) z.property.1.symm).trans
          (Fin.cons_self_tail z.val)) }
  let gauge (b : Fin (n + 2) → JetLeg) (y : Fin (n + 1) → Q[Γ]) :=
    ∏ j, finiteVolumeBBFLegGauge Γ τ (b j.succ).1 (y j)
  have hsum (J : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → ℤ × ℤ) → ℂ)
      (b : Fin (n + 2) → JetLeg) (y : Fin (n + 1) → Q[Γ]) :
      (∑' z : Y y, (∏ j, χ (b j) ((Fin.cons (α := fun _ => ℤ × ℤ) 0 z.val) j)) * J b (Fin.cons 0 z.val)) =
        gauge b y * R J b y := by
    calc
      _ = ∑' z : P y, (∏ j, χ (b j) (z.val j)) * J b z.val :=
        (E y).tsum_eq (fun z : P y => (∏ j, χ (b j) (z.val j)) * J b z.val)
      _ = _ := finiteVolumeBBF_pinned_lift_tsum_eq_periodization Γ τ b y (J b)
  have hinv (b : Fin (n + 2) → JetLeg) (y : Fin (n + 1) → Q[Γ]) :
      (gauge b y)⁻¹ * (gauge b y * R F b y) = R F b y := by
    rw [← mul_assoc, inv_mul_cancel₀ _, one_mul]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold finiteVolumeBBFLegGauge
    split_ifs
    · exact inv_ne_zero ((τ _).val_isUnit _).ne_zero
    · exact ((τ _).val_isUnit _).ne_zero
  have hraw : R F = fun b y => (gauge b y)⁻¹ * ∑' z : Y y, G b (Fin.cons 0 z.val) := by
    funext b y
    rw [show (∑' z : Y y, G b (Fin.cons 0 z.val)) = gauge b y * R F b y from hsum F b y]
    exact (hinv b y).symm
  have hproj := finiteVolumeBBFAlternatingRow_eq_periodized_alternating Γ τ G ht hs a x
  rw [hraw]
  change finiteVolumeBBFAlternatingRow Γ τ
    (fun b y => (gauge b y)⁻¹ * ∑' z : Y y, G b (Fin.cons 0 z.val)) a x = _
  rw [hproj]
  simp_rw [show ∀ z, jetKernelOneStepAlternating G a z =
    (∏ j, χ (a j) (z j)) * jetKernelOneStepAlternating F a z from
      jetKernelOneStepAlternating_mul_legPhase (fun b y => χ b y) F a]
  rw [hsum]
  have hn : gauge a x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold finiteVolumeBBFLegGauge
    split_ifs
    · exact inv_ne_zero ((τ _).val_isUnit _).ne_zero
    · exact ((τ _).val_isUnit _).ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end TiltedIsing.Impl.RG
