-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFPinnedImages
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import Mathlib.Tactic

/-! # Signed periodization at the selected endpoint pivot

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The input chart pins the first field. A BBF history
may instead pin the retained root field, so the image sum is
recentered in each endpoint while preserving the complete word.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Exact index change from images of a first-pinned word to all
lifts of the same quotient word pinned at a selected occurrence. -/
@[expose] noncomputable def finiteVolumeBBFEndpointImageEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin (n + 1) → Q[Γ]) (j : Fin (n + 1)) :
    (Fin n → Γ) ≃ {z : Fin (n + 1) → ℤ × ℤ //
      z j = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x j} := by
  let q : Fin n → Q[Γ] := fun i => x i.succ - x 0
  let E : (Fin n → Γ) ≃ {z : Fin (n + 1) → ℤ × ℤ //
      z 0 = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x 0} := by
    refine
      { toFun := fun γ => ⟨Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q, γ)), rfl, ?_⟩
        invFun := fun z i => ((infraredTorusImageEquiv Γ).symm (z.val i.succ)).2
        left_inv := ?_
        right_inv := ?_ }
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · exact infraredTorusImageEquiv_quotient Γ (q k) (γ k)
    · intro γ
      funext i
      change ((infraredTorusImageEquiv Γ).symm (infraredTorusImageEquiv Γ (q i, γ i))).2 = γ i
      rw [Equiv.symm_apply_apply]
    · intro z
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact z.property.1.symm
      · let u := (infraredTorusImageEquiv Γ).symm (z.val k.succ)
        have hu : infraredTorusImageEquiv Γ u = z.val k.succ :=
          (infraredTorusImageEquiv Γ).apply_symm_apply _
        have hq : u.1 = q k := by
          rw [← infraredTorusImageEquiv_quotient Γ u.1 u.2]
          exact (congrArg (fun a : ℤ × ℤ => (a : Q[Γ])) hu).trans (z.property.2 _)
        change infraredTorusImageEquiv Γ (q k, u.2) = z.val k.succ
        rw [← hq]
        exact hu
  refine E.trans
    { toFun := fun z => ⟨fun i => z.val i - z.val j, sub_self _, ?_⟩
      invFun := fun z => ⟨fun i => z.val i - z.val 0, sub_self _, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    dsimp only
    rw [QuotientAddGroup.mk_sub, z.property.2, z.property.2]
    abel
  · intro i
    dsimp only
    rw [QuotientAddGroup.mk_sub, z.property.2, z.property.2]
    abel
  · intro z
    apply Subtype.ext
    funext i
    change z.val i - z.val j - (z.val 0 - z.val j) = z.val i
    rw [z.property.1]
    abel
  · intro z
    apply Subtype.ext
    funext i
    change z.val i - z.val 0 - (z.val j - z.val 0) = z.val i
    rw [z.property.1]
    abel

/-- The actual gauged chart input is the absolutely convergent signed
sum of the bulk row at all lifts rooted at the selected endpoint pivot. -/
theorem finiteVolumeBBFPhysicalInput_hasSum_at_pivot
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (n : ℕ) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → Q[Γ]) (pivot : Fin (n + 2)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun (a : JetLeg) => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    let Y := {z : Fin (n + 2) → ℤ × ℤ //
      z pivot = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x pivot}
    let F := fun z : Y => if jetKernelOneStepWordColorMask b α then
      V.value (n + 2) α z.val * ∏ j, χ (α j) (z.val j) else 0
    Summable (fun z => ‖F z‖) ∧ HasSum F (finiteVolumeBBFPhysicalInput Γ τ κ ρ s u n b α x) := by
  intro τ χ phase hphase u Y F
  let q : Fin (n + 1) → Q[Γ] := fun i => x i.succ - x 0
  let e := finiteVolumeBBFEndpointImageEquiv Γ x pivot
  let z (γ : Fin (n + 1) → Γ) : Fin (n + 2) → ℤ × ℤ :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q, γ))
  have ht := finiteVolumeBBFPhysicalInput_periodizedChart V Γ τ κ ρ s hκ hρ hs hV n b α x hphase
  have he (γ : Fin (n + 1) → Γ) :
      F (e γ) = if jetKernelOneStepWordColorMask b α then
        V.value (n + 2) α (z γ) * ∏ j : Fin (n + 1), χ (α j.succ) (z γ j.succ) else 0 := by
    change (if jetKernelOneStepWordColorMask b α then
      V.value (n + 2) α (fun i => z γ i - z γ pivot) *
        ∏ j, χ (α j) (z γ j - z γ pivot) else 0) = _
    split_ifs <;> try rfl
    by_cases hbal : InfraredBalancedLabels (fun i => (α i).1)
    · have hh := finiteVolumeBBF_gaugedBulkInput_translate V θ α hbal (z γ) (-(z γ pivot))
      simp only [← sub_eq_add_neg] at hh
      rw [show V.value (n + 2) α (fun i => z γ i - z γ pivot) *
          (∏ j, χ (α j) (z γ j - z γ pivot)) =
          V.value (n + 2) α (z γ) * ∏ j, χ (α j) (z γ j) from hh]
      simp only [Fin.prod_univ_succ, show z γ 0 = 0 from rfl, AddChar.map_zero_eq_one, one_mul]
    · have hzero := V.support (n + 2) α (fun h => hbal h.2.2)
      simp [hzero]
  have habs : Summable (fun γ => ‖F (e γ)‖) := by
    simp_rw [he]
    by_cases hb : jetKernelOneStepWordColorMask b α
    · simp only [hb, ite_true]
      have hh := V.periodizedRelativeRow_summable Γ n α (phase n α) (hphase n α) q hκ hρ hs hV
      have hτ (w : Fin 2) (v : ℤ × ℤ) : ‖τ w v‖ = 1 := by
        rw [show τ w v = finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) v * θ v from rfl,
          norm_mul, hθ, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      have hnorm (a : JetLeg) (v : ℤ × ℤ) : ‖χ a v‖ = 1 := by
        simp only [χ]
        split_ifs
        · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
        · exact hτ _ _
      simp only [norm_mul, norm_prod, hnorm, Finset.prod_const_one, mul_one]
      simpa only [norm_mul, norm_prod, hphase, Finset.prod_const_one, one_mul, q, z] using hh
    · simp [hb]
  refine ⟨e.summable_iff.mp habs, e.hasSum_iff.mp ?_⟩
  apply habs.of_norm.hasSum_iff.mpr
  rw [ht]
  simp_rw [he]
  split_ifs <;> simp [z, q, χ]

/-- The normalized lattice endpoint in the same periodic gauge and
color sector as the corresponding quotient-chart input. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.liftedInput
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) : ℂ :=
  let e := finCongr (d.length i)
  let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
    (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
  let c : ℂ := ((ρ ^ (d.family.words i).length * (Real.sqrt s) ^ (d.family.words i).length : ℝ) : ℂ) *
    ∏ j, (s : ℂ) ^ (α j).2.order
  c * (if jetKernelOneStepWordColorMask (d.color i) (α ∘ e.symm) then
    (V i).value (d.degree i + 2) (α ∘ e.symm) (x ∘ e.symm) *
      ∏ j, χ (α j) (x j) else 0)

/-- Physical Fermi phases cancel after gauging, so the complete lattice
endpoint may be evaluated either at its absolute or its relative positions. -/
theorem JetKernelOneStepColorDatum.liftedInput_translate
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) (u : ℤ × ℤ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    d.liftedInput V τ ρ s i α (fun j => x j + u) = d.liftedInput V τ ρ s i α x := by
  intro τ
  unfold JetKernelOneStepColorDatum.liftedInput
  dsimp only
  split_ifs with h
  · let e := finCongr (d.length i)
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    by_cases hbal : InfraredBalancedLabels (fun j => ((α ∘ e.symm) j).1)
    · have hG := finiteVolumeBBF_gaugedBulkInput_translate (V i) θ
        (α ∘ e.symm) hbal (x ∘ e.symm) u
      dsimp only at hG
      change
        (V i).value (d.degree i + 2) (α ∘ e.symm) (fun j => x (e.symm j) + u) *
          (∏ j : Fin (d.degree i + 2), χ (α (e.symm j)) (x (e.symm j) + u)) =
        (V i).value (d.degree i + 2) (α ∘ e.symm) (x ∘ e.symm) *
          (∏ j : Fin (d.degree i + 2), χ (α (e.symm j)) (x (e.symm j))) at hG
      rw [Equiv.prod_comp e.symm (fun j => χ (α j) (x j + u)),
        Equiv.prod_comp e.symm (fun j => χ (α j) (x j))] at hG
      exact congrArg (_ * ·) hG
    · have hm := (V i).support (d.degree i + 2) (α ∘ e.symm) (fun hh => hbal hh.2.2)
      change _ * ((V i).value (d.degree i + 2) (α ∘ e.symm)
        (fun j => x (e.symm j) + u) * _) =
          _ * ((V i).value (d.degree i + 2) (α ∘ e.symm) (x ∘ e.symm) * _)
      rw [hm (fun j => x (e.symm j) + u), hm (x ∘ e.symm)]
      simp only [zero_mul, mul_zero]
  · rfl

private theorem liftedInput_value_cast {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    {m n : ℕ} (e : m = n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    V.value m (α ∘ Fin.cast e) (x ∘ Fin.cast e) = V.value n α x := by
  subst m
  rfl

/-- The lattice input used on the lift is the genuine bulk color
contraction's masked input, multiplied by the engineering and
external phase factors of the quotient coordinates. -/
theorem JetKernelOneStepColorDatum.liftedInput_eq_masked
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) :
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    d.liftedInput V τ ρ s i α x =
      ((ρ ^ (d.family.words i).length * (Real.sqrt s) ^ (d.family.words i).length : ℝ) : ℂ) *
        (∏ j, (s : ℂ) ^ (α j).2.order) *
        (∏ j, χ (α j) (x j)) * jetKernelOneStepMaskedInput d.family d.mask V i α x := by
  intro χ
  let e := finCongr (d.length i)
  have hm : jetKernelOneStepWordColorMask (d.color i) (α ∘ e.symm) ↔ d.mask i α := by
    unfold jetKernelOneStepWordColorMask JetKernelOneStepColorDatum.mask
    change (∀ j, ((α (e.symm j)).1.val % 2 = 0 ↔ d.color i j = true)) ↔
      ∀ j, ((α j).1.val % 2 = 0 ↔ d.color i (e j) = true)
    constructor
    · intro h j
      simpa only [e.symm_apply_apply] using h (e j)
    · intro h j
      simpa only [e.apply_symm_apply] using h (e.symm j)
  have hv : (V i).value (d.degree i + 2) (α ∘ e.symm) (x ∘ e.symm) =
      (V i).value (d.family.words i).length α x :=
    liftedInput_value_cast (V i) (d.length i).symm α x
  unfold JetKernelOneStepColorDatum.liftedInput jetKernelOneStepMaskedInput
  change _ * (if jetKernelOneStepWordColorMask (d.color i) (α ∘ e.symm) then
    (V i).value (d.degree i + 2) (α ∘ e.symm) (x ∘ e.symm) * (∏ j, χ (α j) (x j)) else 0) = _
  by_cases h : d.mask i α
  · rw [if_pos (hm.mpr h), if_pos h, hv]
    ring
  · rw [if_neg (fun h' => h (hm.mp h')), if_neg h, mul_zero, mul_zero]

/-- The signed image expansion with the exact engineering factors
used by the actual selected quotient chart. -/
theorem JetKernelOneStepColorDatum.quotientInput_hasSum_at_pivot
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : ∀ i, (V i).FiniteAt κ ρ s)
    (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → Q[Γ]) (pivot : Fin (d.family.words i).length) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun (a : JetLeg) => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let Y := {z : Fin (d.family.words i).length → ℤ × ℤ //
      z pivot = 0 ∧ ∀ j, (z j : Q[Γ]) = x j - x pivot}
    let scale : ℂ :=
      ((ρ ^ (d.family.words i).length * (Real.sqrt s) ^ (d.family.words i).length : ℝ) : ℂ) *
        ∏ j, (s : ℂ) ^ (α j).2.order
    let F := fun z : Y => d.liftedInput V τ ρ s i α z.val
    Summable (fun z => ‖F z‖) ∧ HasSum F (d.quotientInput Γ τ κ s u i α x) := by
  intro τ χ phase hphase u Y scale F
  let e := finCongr (d.length i)
  let E : Y ≃ {z : Fin (d.degree i + 2) → ℤ × ℤ //
      z (e pivot) = 0 ∧ ∀ j, (z j : Q[Γ]) = (x ∘ e.symm) j - (x ∘ e.symm) (e pivot)} :=
    { toFun := fun z => ⟨z.val ∘ e.symm, by simpa [Function.comp_apply] using z.property.1,
        by intro j; simpa [Function.comp_apply] using z.property.2 (e.symm j)⟩
      invFun := fun z => ⟨z.val ∘ e, z.property.1,
        by intro j; simpa [Function.comp_apply] using z.property.2 (e j)⟩
      left_inv := by intro z; apply Subtype.ext; funext j; simp
      right_inv := by intro z; apply Subtype.ext; funext j; simp }
  obtain ⟨habs, hsum⟩ := finiteVolumeBBFPhysicalInput_hasSum_at_pivot (V i) Γ θ hθ
    κ ρ s hκ hρ hs (hV i) (d.degree i) (d.color i) (α ∘ e.symm) (x ∘ e.symm) (e pivot) hphase
  have hprod (z : Y) : (∏ j, χ ((α ∘ e.symm) j) ((E z).val j)) =
      ∏ j, χ (α j) (z.val j) := e.symm.prod_comp (fun j => χ (α j) (z.val j))
  have hs' := (E.hasSum_iff.mpr (hsum.mul_left scale))
  have hsum' : HasSum F (scale * d.quotientPhysicalInput Γ τ κ ρ s u i α x) := by
    unfold JetKernelOneStepColorDatum.quotientPhysicalInput
    apply hs'.congr_fun
    intro z
    dsimp only [Function.comp_apply]
    change F z = scale * (if jetKernelOneStepWordColorMask (d.color i) (α ∘ e.symm) then
      (V i).value (d.degree i + 2) (α ∘ e.symm) (z.val ∘ e.symm) *
        (∏ j, χ ((α ∘ e.symm) j) ((E z).val j)) else 0)
    rw [hprod]
    rfl
  refine ⟨?_, ?_⟩
  · apply ((E.summable_iff.mpr habs).mul_left ‖scale‖).congr
    intro z
    simp only [Function.comp_apply]
    change ‖scale‖ * ‖(if jetKernelOneStepWordColorMask (d.color i) (α ∘ e.symm) then
      (V i).value (d.degree i + 2) (α ∘ e.symm) (z.val ∘ e.symm) *
        (∏ j, χ ((α ∘ e.symm) j) ((E z).val j)) else 0)‖ = ‖F z‖
    rw [hprod]
    exact (norm_mul _ _).symm
  · rw [d.quotientInput_eq_scaled_physical Γ τ κ ρ s hρ hs u i α x]
    exact hsum'

/-- All lifts of a complete pinned word are obtained by taking the
independent endpoint rows and adding one period to each child anchor.
The same base anchors are used for every endpoint image. -/
@[expose] noncomputable def finiteVolumeBBFPinnedEndpointLiftEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (root : Fin r) (pivot : (i : Fin r) → Fin (a.words i).length)
    (z : {z : Fin N → JetLeg × Q[Γ] //
      (z ((a.words root).get (pivot root))).2 = 0})
    (base : {base : Fin r → ℤ × ℤ // base root = 0})
    (hbase : ∀ i, (base.val i : Q[Γ]) = (z.val ((a.words i).get (pivot i))).2) :
    let P := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
    let x := fun i (j : Fin (a.words i).length) => (z.val ((a.words i).get j)).2
    {v : {v : Fin N → JetLeg × (ℤ × ℤ) //
      (v ((a.words root).get (pivot root))).2 = 0} // P ∘ v.val = z.val} ≃
      (((i : Fin r) → {y : Fin (a.words i).length → ℤ × ℤ //
        y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) = x i j - x i (pivot i)}) ×
        {η : Fin r → Γ // η root = 0}) := by
  intro P x
  let u := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot z
  let R (i : Fin r) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}
  let Y (i : Fin r) := {y : Fin (a.words i).length → ℤ × ℤ //
    y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) = x i j - x i (pivot i)}
  let e (i : Fin r) : {w : R i // ∀ j, P (w.val j) = (u.1 i).val j} ≃ Y i :=
    { toFun := fun w => ⟨fun j => (w.val.val j).2, w.val.property,
        fun j => congrArg Prod.snd (w.property j)⟩
      invFun := fun w => ⟨⟨fun j => (((u.1 i).val j).1, w.val j), w.property.1⟩,
        fun j => Prod.ext rfl (w.property.2 j)⟩
      left_inv := by
        intro w
        apply Subtype.ext
        apply Subtype.ext
        funext j
        exact Prod.ext (congrArg Prod.fst (w.property j)).symm rfl
      right_inv := fun _ => Subtype.ext rfl }
  let f : {v : {v : Fin r → ℤ × ℤ // v root = 0} // ∀ i, (v.val i : Q[Γ]) = u.2.val i} ≃
      {η : Fin r → Γ // η root = 0} :=
    { toFun := fun v => ⟨fun i => ⟨v.val.val i - base.val i,
        QuotientAddGroup.eq_iff_sub_mem.mp ((v.property i).trans (hbase i).symm)⟩,
        Subtype.ext (by
          change v.val.val root - base.val root = 0
          rw [v.val.property, base.property, sub_zero])⟩
      invFun := fun η => ⟨⟨fun i => base.val i + (η.val i).val, by
        change base.val root + (η.val root).val = 0
        rw [base.property, η.property]
        rfl⟩, fun i => by
        change ((base.val i + (η.val i).val : ℤ × ℤ) : Q[Γ]) = _
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr (η.val i).property,
          add_zero]
        exact hbase i⟩
      left_inv := by
        intro v
        apply Subtype.ext
        apply Subtype.ext
        funext i
        change base.val i + (v.val.val i - base.val i) = v.val.val i
        abel
      right_inv := by
        intro η
        apply Subtype.ext
        funext i
        apply Subtype.ext
        change base.val i + (η.val i).val - base.val i = (η.val i).val
        abel }
  exact (finiteVolumeBBFPinnedWordLiftEquiv Γ a root pivot z).trans
    ((Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight e)).prodCongr f)

/-- Reconstruct a selected lifted occurrence from its endpoint
relative position and the anchor period of its owner. -/
theorem finiteVolumeBBFPinnedEndpointLiftEquiv_symm_apply
    (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (root : Fin r) (pivot : (i : Fin r) → Fin (a.words i).length)
    (z : {z : Fin N → JetLeg × Q[Γ] //
      (z ((a.words root).get (pivot root))).2 = 0})
    (base : {base : Fin r → ℤ × ℤ // base root = 0})
    (hbase : ∀ i, (base.val i : Q[Γ]) = (z.val ((a.words i).get (pivot i))).2) :
    let e := finiteVolumeBBFPinnedEndpointLiftEquiv Γ a root pivot z base hbase
    let x := fun i (j : Fin (a.words i).length) => (z.val ((a.words i).get j)).2
    ∀ (y : (i : Fin r) → {y : Fin (a.words i).length → ℤ × ℤ //
      y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) = x i j - x i (pivot i)})
      (η : {η : Fin r → Γ // η root = 0}) (j : Fin N),
      (e.symm (y, η)).val.val j =
        ((z.val j).1, (y (a.owner j)).val (a.wordSlot j) +
          (base.val (a.owner j) + (η.val (a.owner j)).val)) := by
  intro e x y η j
  let Y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot :=
    fun i => ⟨fun j => ((z.val ((a.words i).get j)).1, (y i).val j), (y i).property.1⟩
  let b : {b : Fin r → ℤ × ℤ // b root = 0} := ⟨fun i => base.val i + (η.val i).val, by
    change base.val root + (η.val root).val = 0
    rw [base.property, η.property]
    rfl⟩
  change ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot).symm
    (Y, b)).val j = _
  rw [jetBBFSpatialEquiv_symm_occurrence]
  change ((z.val ((a.words (a.owner j)).get (a.wordSlot j))).1, _) = _
  rw [a.get_wordSlot]
  rfl

end TiltedIsing.Impl.RG
