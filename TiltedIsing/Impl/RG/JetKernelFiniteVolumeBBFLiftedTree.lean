-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSignedDefect
import Mathlib.Tactic

/-! # Signed lift expansion of the selected tree lines

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The tree lines determine the relative periods of
the child anchors. The same selected edge order is used on the quotient
and on the lattice.
-/

public section
open Classical
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Quotient tree-line product expanded over pinned lifts of the
child anchors, for any fixed lifts of the within-child positions.
No sum over residual images is performed here. -/
theorem sourceRGShellBounds_selectedTree_hasSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let s := infraredScale D.shell k
    let F := fun l m : JetLeg => fun x : ℤ × ℤ => τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => ((z (Fin.castAdd n i)).1, ((z (Fin.castAdd n i)).2 : Q[Γ])))
    let lifted := fun (η : {η : Fin (r + 1) → Γ // η root = 0}) j =>
      ((z j).1, (z j).2 + (η.val (a.owner j)).val)
    let C := fun η => jetKernelOneStepCovariance (fun l m => F l.1 m.1 (l.2 - m.2))
      (fun i => lifted η (Fin.castAdd n i))
    let M := fun i : Fin h.1.val.toList.length =>
      let l := z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))
      let m := z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)))
      ∑' x, ‖F l.1 m.1 x‖
    Summable (fun η => ‖contractionCovarianceProduct (C η) h.2.val‖) ∧
      HasSum (fun η => contractionCovarianceProduct (C η) h.2.val)
        (contractionCovarianceProduct J h.2.val) ∧
      (∑' η, ‖contractionCovarianceProduct (C η) h.2.val‖) ≤ ∏ i, M i := by
  intro s F J lifted C M
  let T := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc : T.Connected := (wickSpanningTrees_isTree h.1.property).connected
  let ι := {v : Fin (r + 1) // v ≠ root}
  let ix : ι ≃ Fin h.1.val.toList.length :=
    jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let b := jetKernelOneStepParentBlackSlot a h root
  let w := jetKernelOneStepParentWhiteSlot a h root
  let e := finiteVolumeBBFAnchorImageEquiv T hc root (fun v => a.owner (b v) = v.val)
    (fun _ => (0 : Γ))
  let L (v : ι) (γ : Γ) := F (z (b v)).1 (z (w v)).1
    ((z (b v)).2 - (z (w v)).2 + γ.val)
  let B i := jetKernelOneStepHistoryBlackEmbedding h.2.val i
  let W i := jetKernelOneStepHistoryWhiteEmbedding h.2.val i
  have hline (v : ι) := sourceRGShellBounds_unitPairing_hasSum_at_lift Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg (z (b v)).1 (z (w v)).1 ((z (b v)).2 - (z (w v)).2)
  have hsum (v : ι) : HasSum (L v) (J (B (ix v)) (W (ix v))) := by
    simpa only [L, J, jetKernelOneStepCovariance, B, W, b, w, ix,
      jetKernelOneStepParentBlackSlot, jetKernelOneStepParentWhiteSlot,
      finiteVolumeJetBBFUnitPairing, QuotientAddGroup.mk_sub, sub_zero, s] using (hline v).2.1
  let L' := fun i => L (ix.symm i)
  have habs (i : Fin h.1.val.toList.length) : Summable (fun γ => ‖L' i γ‖) :=
    (hline (ix.symm i)).1
  have hprod := jetWick_split_product_hasSum L' (fun i => J (B i) (W i)) habs
    (fun i => by simpa only [L', ix.apply_symm_apply] using hsum (ix.symm i))
  have hmass (i : Fin h.1.val.toList.length) : (∑' γ, ‖L' i γ‖) ≤ M i := by
    simpa only [L', L, M, ix, b, w, jetKernelOneStepParentBlackSlot,
      jetKernelOneStepParentWhiteSlot, Equiv.apply_symm_apply, F, s] using
        (hline (ix.symm i)).2.2
  have hn := jetKernelOneStep_fintype_product_rows (fun i γ => ‖L' i γ‖)
    M (fun _ _ => norm_nonneg _) habs hmass
  let E := e.trans (Equiv.piCongrLeft (fun _ => Γ) ix)
  have hcoords (η : {η : Fin (r + 1) → Γ // η root = 0}) (v : ι) :
      E η (ix v) = η.val (a.owner (b v)) - η.val (a.owner (w v)) := by
    change (Equiv.piCongrLeft (fun _ => Γ) ix) (e η) (ix v) = _
    rw [Equiv.piCongrLeft_apply_apply]
    simpa only [e, zero_sub, neg_zero, zero_add] using
      finiteVolumeBBFAnchorImageEquiv_apply T hc root (fun v => a.owner (b v))
        (fun v => a.owner (w v)) (fun v => jetKernelOneStep_parent_slot_owners a h root v)
        (fun _ => 0) (fun _ => 0) η v
  have he (η : {η : Fin (r + 1) → Γ // η root = 0}) :
      (∏ i, L' i (E η i)) = contractionCovarianceProduct (C η) h.2.val := by
    rw [jetKernelOneStep_history_covariance_prod]
    apply Finset.prod_congr rfl
    intro i _
    have he' := hcoords η (ix.symm i)
    rw [ix.apply_symm_apply] at he'
    dsimp only [L', L]
    rw [he']
    have hpos : (z (b (ix.symm i))).2 - (z (w (ix.symm i))).2 +
        (η.val (a.owner (b (ix.symm i))) - η.val (a.owner (w (ix.symm i)))).val =
        ((z (b (ix.symm i))).2 + (η.val (a.owner (b (ix.symm i)))).val) -
          ((z (w (ix.symm i))).2 + (η.val (a.owner (w (ix.symm i)))).val) := by
      change _ + (_ - _) = _
      abel
    rw [hpos]
    have bslot : b (ix.symm i) = Fin.castAdd n (Fin.castAdd q (B i)) := by
      change Fin.castAdd n (Fin.castAdd q (B (ix (ix.symm i)))) = _
      rw [ix.apply_symm_apply]
    have wslot : w (ix.symm i) = Fin.castAdd n (Fin.natAdd q (W i)) := by
      change Fin.castAdd n (Fin.natAdd q (W (ix (ix.symm i)))) = _
      rw [ix.apply_symm_apply]
    rw [bslot, wslot]
    rfl
  have he' (η) : (∏ i, ‖L' i (E η i)‖) =
      ‖contractionCovarianceProduct (C η) h.2.val‖ := by rw [← norm_prod, he]
  refine ⟨(hn.1.comp_injective E.injective).congr he', ?_, ?_⟩
  · rw [jetKernelOneStep_history_covariance_prod]
    exact (E.hasSum_iff.mpr hprod).congr_fun (fun η => (he η).symm)
  · simp_rw [← he']
    rw [E.tsum_eq (fun γ => ∏ i, ‖L' i (γ i)‖)]
    exact hn.2

/-- Torus and lattice BBF terms over the same anchor lifts. Every
summand keeps its complete interpolated residual integral. A common
scalar can include the fermionic sign and the fixed endpoint factors. -/
theorem sourceRGShellBounds_selectedTree_sub_eq_liftSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (coeff : ℂ) :
    let s := infraredScale D.shell k
    let F := fun l m : JetLeg => fun x : ℤ × ℤ => τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => ((z (Fin.castAdd n i)).1, ((z (Fin.castAdd n i)).2 : Q[Γ])))
    let lifted := fun (η : {η : Fin (r + 1) → Γ // η root = 0}) j =>
      ((z j).1, (z j).2 + (η.val (a.owner j)).val)
    let C := fun η => jetKernelOneStepCovariance (fun l m => F l.1 m.1 (l.2 - m.2))
      (fun i => lifted η (Fin.castAdd n i))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let L := fun η => contractionCovarianceProduct (C η) h.2.val
    let M := fun i : Fin h.1.val.toList.length =>
      let l := z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))
      let m := z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)))
      ∑' x, ‖F l.1 m.1 x‖
    Summable (fun η => ‖coeff * (L η * I (C η))‖) ∧
      (∑' η, ‖coeff * (L η * I (C η))‖) ≤ ‖coeff‖ * ∏ i, M i ∧
      coeff * (contractionCovarianceProduct J h.2.val * I J) -
        (∑' η, coeff * (L η * I (C η))) =
        ∑' η, coeff * (L η * (I J - I (C η))) := by
  intro s F J lifted C I L M
  obtain ⟨H, hn, hi, A, B, hAB, hA, hB⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  letI := hn
  letI := hi
  have hG (l m : JetLeg × (ℤ × ℤ)) : F l.1 m.1 (l.2 - m.2) = ⟪A l, B m⟫_ℂ := by
    rw [← hAB]
    simp only [F, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
      sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, sub_zero, s]
  have hI (η : {η : Fin (r + 1) → Γ // η root = 0}) : ‖I (C η)‖ ≤ 1 := by
    let p (i : Fin q) := lifted η (Fin.castAdd n (Fin.castAdd q i))
    let u (j : Fin q) := lifted η (Fin.castAdd n (Fin.natAdd q j))
    have hm : C η = fun i j => ⟪A (p i), B (u j)⟫_ℂ := Matrix.ext fun i j => hG _ _
    rw [hm]
    exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
      (A ∘ p) (B ∘ u) (fun i => hA (p i)) (fun j => hB (u j))
  have hl := sourceRGShellBounds_selectedTree_hasSum Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg a h root z
  have hl₁ : Summable (fun η => ‖L η‖) := hl.1
  have hl₂ : HasSum L (contractionCovarianceProduct J h.2.val) := hl.2.1
  have hmaj (η) : ‖coeff * (L η * I (C η))‖ ≤ ‖coeff‖ * ‖L η‖ := by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hI η)) (norm_nonneg _)
  have hpos := hl₁.mul_left ‖coeff‖
  have hp := hpos.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj
  refine ⟨hp, (hp.tsum_le_tsum hmaj hpos).trans ?_, ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hl.2.2 (norm_nonneg _)
  have ht := (hl₂.mul_right (I J)).mul_left coeff
  rw [← ht.tsum_eq, ← ht.summable.tsum_sub hp.of_norm]
  apply tsum_congr
  intro η
  simp only [mul_sub]

private theorem summable_fiber_mul_of_uniform_bound
    {X Y : Type*} (f : X → ℝ) (g : X → Y → ℝ) (M : ℝ)
    (hf : Summable f) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x y, 0 ≤ g x y)
    (hg : ∀ x, Summable (g x)) (hM : ∀ x, (∑' y, g x y) ≤ M) :
    Summable (fun v : X × Y => f v.1 * g v.1 v.2) := by
  apply (summable_prod_of_nonneg (fun v => mul_nonneg (hf₀ v.1) (hg₀ v.1 v.2))).mpr
  refine ⟨fun x => (hg x).mul_left (f x), ?_⟩
  simp_rw [tsum_mul_left]
  exact (hf.mul_right M).of_nonneg_of_le
    (fun x => mul_nonneg (hf₀ x) (tsum_nonneg (hg₀ x)))
    (fun x => mul_le_mul_of_nonneg_left (hM x) (hf₀ x))

/-- Expand the incoming endpoint rows and the selected tree lines on
one common index, then subtract the planar value term by term. Only
absolute summability of each original endpoint image row is needed
for this signed identity. -/
theorem sourceRGShellBounds_selectedTree_sub_eq_endpointLiftSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Q[Γ])
    {Y : Fin (r + 1) → Type*} (Z : ((i : Fin (r + 1)) → Y i) →
      Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (hZ : ∀ y i, ((Z y i).1, ((Z y i).2 : Q[Γ])) = z i)
    (K : (i : Fin (r + 1)) → Y i → ℂ) (U : Fin (r + 1) → ℂ)
    (hK : ∀ i, Summable (fun y => ‖K i y‖)) (hU : ∀ i, HasSum (K i) (U i))
    (coeff : ℂ) :
    let s := infraredScale D.shell k
    let F := fun l m : JetLeg => fun x : ℤ × ℤ => τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => z (Fin.castAdd n i))
    let lifted := fun y (η : {η : Fin (r + 1) → Γ // η root = 0}) j =>
      ((Z y j).1, (Z y j).2 + (η.val (a.owner j)).val)
    let C := fun y η => jetKernelOneStepCovariance (fun l m => F l.1 m.1 (l.2 - m.2))
      (fun i => lifted y η (Fin.castAdd n i))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let L := fun y η => contractionCovarianceProduct (C y η) h.2.val
    let c := fun y : (i : Fin (r + 1)) → Y i => coeff * ∏ i, K i (y i)
    Summable (fun (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) =>
      ‖c v.1 * (L v.1 v.2 * I (C v.1 v.2))‖) ∧
      Summable (fun (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) =>
        ‖c v.1 * (L v.1 v.2 * (I J - I (C v.1 v.2)))‖) ∧
      coeff * ((∏ i, U i) * (contractionCovarianceProduct J h.2.val * I J)) -
        (∑' y, ∑' η, c y * (L y η * I (C y η))) =
        ∑' y, ∑' η, c y * (L y η * (I J - I (C y η))) := by
  intro s F J lifted C I L c
  let T := contractionCovarianceProduct J h.2.val * I J
  let B := fun y => ∑' η, c y * (L y η * I (C y η))
  let Df := fun y => ∑' η, c y * (L y η * (I J - I (C y η)))
  let M := fun i : Fin h.1.val.toList.length =>
    let l := z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))
    let m := z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)))
    ∑' x, ‖F l.1 m.1 x‖
  let bulk (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
    c y * (L y η * I (C y η))
  have hpoint (y) : Summable (fun η => ‖bulk y η‖) ∧
      (∑' η, ‖bulk y η‖) ≤ ‖c y‖ * ∏ i, M i ∧ c y * T - B y = Df y := by
    have hb := sourceRGShellBounds_selectedTree_sub_eq_liftSum Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg hcost a h root (Z y) (c y)
    dsimp only at hb
    simp only [hZ] at hb
    have ha (i) : (Z y i).1 = (z i).1 := congrArg Prod.fst (hZ y i)
    simp only [ha] at hb
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bulk, L, C, lifted, I, F, s, ha] using hb.1
    · simpa only [bulk, M, L, C, lifted, I, F, s, ha] using hb.2.1
    · simpa only [B, Df, T, J, L, C, lifted, I, F, s, ha] using hb.2.2
  have hprod := jetWick_split_product_hasSum K U hK hU
  have ht := (hprod.mul_left coeff).mul_right T
  have hc : Summable (fun y => ‖c y‖) := by
    simp only [c, norm_mul, norm_prod]
    exact ((jetKernelOneStep_fintype_product_rows (fun i y => ‖K i y‖)
      (fun i => ∑' y, ‖K i y‖) (fun _ _ => norm_nonneg _) hK (fun _ => le_rfl)).1).mul_left _
  have hBabs : Summable (fun y => ∑' η, ‖bulk y η‖) :=
    (hc.mul_right (∏ i, M i)).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) (fun y => (hpoint y).2.1)
  have hB : Summable B := (hBabs.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun y => norm_tsum_le_tsum_norm (hpoint y).1)).of_norm
  have hbulk : Summable (fun (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) =>
      ‖bulk v.1 v.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun y => (hpoint y).1, hBabs⟩
  have hL (y) : Summable (fun η => ‖L y η‖) ∧ (∑' η, ‖L y η‖) ≤ ∏ i, M i := by
    have h := sourceRGShellBounds_selectedTree_hasSum Γ τ hτ D k κ c₁ cΓ cGram g hm hg a h root (Z y)
    dsimp only at h
    have ha (i) : (Z y i).1 = (z i).1 := congrArg Prod.fst (hZ y i)
    simp only [ha] at h
    simpa only [L, C, lifted, F, s, ha] using And.intro h.1 h.2.2
  let R := fun y => ‖c y‖ * ‖I J‖
  have hR (y) : 0 ≤ R y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hTorus : Summable (fun (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) =>
      R v.1 * ‖L v.1 v.2‖) :=
    summable_fiber_mul_of_uniform_bound R (fun y η => ‖L y η‖) (∏ i, M i)
      (hc.mul_right ‖I J‖) hR (fun _ _ => norm_nonneg _) (fun y => (hL y).1)
      (fun y => (hL y).2)
  have hdefect : Summable (fun (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) =>
      ‖c v.1 * (L v.1 v.2 * (I J - I (C v.1 v.2)))‖) := by
    apply (hTorus.add hbulk).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro v
    rw [mul_sub, mul_sub]
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [R, bulk, norm_mul, Pi.add_apply]
    ring
  refine ⟨hbulk, hdefect, ?_⟩
  have hh : HasSum (fun y => c y * T) (coeff * ((∏ i, U i) * T)) := by
    simpa only [c, mul_assoc] using ht
  change coeff * ((∏ i, U i) * T) - (∑' y, B y) = ∑' y, Df y
  rw [← hh.tsum_eq, ← hh.summable.tsum_sub hB]
  exact tsum_congr fun y => (hpoint y).2.2

end TiltedIsing.Impl.RG
