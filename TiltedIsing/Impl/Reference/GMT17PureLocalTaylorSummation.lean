-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPatchActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorValenceTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPinnedRows
import Mathlib.Tactic

/-! # Rooted summation of the signed Taylor remainder -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

variable {N : ℕ}

local notation "G" => Fin (2 * taylorJetDim N)

private noncomputable def jetPoint (g : G) : Fin N × Fin N :=
  ((taylorJetEquiv N).symm (genSite g)).1.1

private noncomputable def jetOrder (g : G) : ℕ :=
  taylorJetDegree ((taylorJetEquiv N).symm (genSite g)).2

private noncomputable def monomialWeight (L : ℝ) (k : ℕ) (κ ρ : ℝ)
    (S : Finset G) : ℝ :=
  let s := ((2 : ℝ)^k)⁻¹
  (s ^ ((S.card : ℝ) / 2 - 2) * s ^ (∑ g ∈ S, jetOrder g)) * ρ ^ S.card *
    Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
      Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))))

private theorem monomialWeight_nonneg (L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (S : Finset G) : 0 ≤ monomialWeight L k κ ρ S := by
  unfold monomialWeight
  positivity

private noncomputable def mass (L : ℝ) (k : ℕ) (κ ρ : ℝ) (Y : Algebra (taylorJetDim N))
    (g : G) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset G => g ∈ S),
    ‖(monomialBasis (taylorJetDim N)).repr Y S‖ * monomialWeight L k κ ρ S

private theorem ofReal_mass (L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Y : Algebra (taylorJetDim N)) (g : G) :
    ENNReal.ofReal (mass L k κ ρ Y g) = taylorJetDiameterPhysicalActivity L N k κ ρ Y g := by
  classical
  unfold mass taylorJetDiameterPhysicalActivity rootedJetActivity
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun S _ => mul_nonneg (norm_nonneg _) (monomialWeight_nonneg L k κ hρ S))]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold monomialWeight taylorJetDiameterWeight
  rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  simp only [jetOrder, mul_assoc]

private theorem mass_sum_le {I : Type*} (is : Finset I) (Y : I → Algebra (taylorJetDim N))
    (L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (g : G) :
    mass L k κ ρ (∑ i ∈ is, Y i) g ≤ ∑ i ∈ is, mass L k κ ρ (Y i) g := by
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [← Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (monomialWeight_nonneg L k κ hρ S)

private theorem word_eq_multi (word : List (TaylorTrimLeg N)) :
    (word.map TaylorTrimLeg.field).prod =
      ExteriorAlgebra.ιMulti ℂ word.length
        (fun i => (Pi.single (word.get i).index 1 : GeneratorSpace (taylorJetDim N))) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [TaylorTrimLeg.field_eq_generator, List.get_eq_getElem]

private theorem word_support_image (word : List (TaylorTrimLeg N)) {α : Type*} [DecidableEq α]
    (f : (Fin N × Fin N) → α) :
    (Finset.univ.image (fun i : Fin word.length => (word.get i).index)).image (f ∘ jetPoint) =
      (taylorWordGridSupport word).image f := by
  classical
  ext x
  simp only [Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    jetPoint, TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply, TaylorTrimLeg.point,
    taylorWordGridSupport, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨word.get i, List.get_mem _ _, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i, rfl⟩

private noncomputable def wordWeight (L : ℝ) (k : ℕ) (κ ρ : ℝ)
    (word : List (TaylorTrimLeg N)) : ℝ :=
  let s := ((2 : ℝ)^k)⁻¹
  (s ^ ((word.length : ℝ) / 2 - 2) *
    s ^ (word.map (fun a => taylorJetDegree a.order)).sum) * ρ ^ word.length *
      Real.exp (κ * Real.sqrt (taylorWordDiameter L N k word))

private theorem wordWeight_nonneg (L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (word : List (TaylorTrimLeg N)) : 0 ≤ wordWeight L k κ ρ word := by
  unfold wordWeight
  positivity

private theorem wordWeight_eq (L : ℝ) (k : ℕ) (κ ρ : ℝ)
    (word : List (TaylorTrimLeg N)) (S : Finset G)
    (hS : (monomialBasis (taylorJetDim N)).repr (word.map TaylorTrimLeg.field).prod S ≠ 0) :
    monomialWeight L k κ ρ S = wordWeight L k κ ρ word := by
  classical
  obtain ⟨hi, hS'⟩ := coord_taylorWord_ne_zero_support word S hS
  have hcard : S.card = word.length := by
    rw [← hS', Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  have horder := sum_taylorWord_labels_of_coord_ne_zero jetOrder word S hS
  simp only [jetOrder, TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply] at horder
  have himage : S.image (taylorJetPosition L N k) =
      (taylorWordGridSupport word).image (scaleTorusPoint L N k) := by
    change S.image (scaleTorusPoint L N k ∘ jetPoint) = _
    rw [← hS']
    exact word_support_image word (scaleTorusPoint L N k)
  unfold monomialWeight wordWeight taylorWordDiameter
  rw [hcard, himage]
  simp only [jetOrder, horder, TaylorTrimLeg.order]

private theorem mass_word_le_on_indices (L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (word : List (TaylorTrimLeg N)) (u c : ℂ) (g : G) :
    mass L k κ ρ (siteRescaleEven c (u • (word.map TaylorTrimLeg.field).prod)) g ≤
      if g ∈ Finset.univ.image (fun i : Fin word.length => (word.get i).index) then ‖c^(word.length / 2) * u‖ *
        wordWeight L k κ ρ word else 0 := by
  classical
  let f (i : Fin word.length) := (word.get i).index
  let T := Finset.univ.image f
  let W := (word.map TaylorTrimLeg.field).prod
  by_cases hf : Function.Injective f
  · have hcard : T.card = word.length := by simp [T, Finset.card_image_of_injective _ hf]
    obtain ⟨sgn, he⟩ := prod_ι_single_eq_sign_smul T word.length hcard f hf
      (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i))
    rw [← ExteriorAlgebra.ιMulti_apply, ← word_eq_multi] at he
    have hsgn : ‖((sgn : ℤ) : ℂ)‖ = 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.units_natAbs, Int.cast_natCast, Nat.cast_one]
    have hT : (monomialBasis (taylorJetDim N)).repr W T ≠ 0 := by
      dsimp only [W]
      rw [he, map_smul, Module.Basis.repr_self]
      simp [← norm_pos_iff, hsgn]
    have hb (S : Finset G) : (monomialBasis (taylorJetDim N)).repr
        (siteRescaleEven c (u • W)) S =
        if S = T then u * (c^(word.length / 2) * ((sgn : ℤ) : ℂ)) else 0 := by
      rw [show W = _ from he]
      simp only [map_smul, siteRescaleEven, Module.Basis.constr_basis, Module.Basis.repr_self,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, hcard]
      by_cases h : S = T
      · subst S
        simp only [ite_true, mul_one]
        ring
      · simp only [h, Ne.symm h, ite_false, mul_zero]
    change mass L k κ ρ (siteRescaleEven c (u • W)) g ≤ _
    unfold mass
    simp_rw [hb]
    by_cases hgt : g ∈ T
    · rw [Finset.sum_eq_single_of_mem T (by simp [hgt])]
      · rw [ite_eq_left hgt, ite_eq_left rfl, wordWeight_eq L k κ ρ word T hT]
        simp only [norm_mul, hsgn, mul_one]
        ring_nf
        exact le_rfl
      · intro S _ hST
        simp [hST]
    · rw [Finset.sum_eq_zero (fun S hS => by
        have hST : S ≠ T := fun heq => hgt (heq ▸ (Finset.mem_filter.mp hS).2)
        simp [hST])]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (wordWeight_nonneg L k κ hρ _)
      · exact le_rfl
  · have hw : W = 0 := by
      rw [show W = _ from word_eq_multi word]
      apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
      exact fun hh => hf (fun _ _ h => hh (congrArg
        (fun a => (Pi.single a 1 : GeneratorSpace (taylorJetDim N))) h))
    change mass L k κ ρ (siteRescaleEven c (u • W)) g ≤ _
    simp only [hw, smul_zero, map_zero, mass, Finsupp.zero_apply, norm_zero, zero_mul,
      Finset.sum_const_zero]
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (wordWeight_nonneg L k κ hρ _)
    · exact le_rfl

private theorem mass_word_le (L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (word : List (TaylorTrimLeg N)) (u c : ℂ) (g : G) :
    mass L k κ ρ (siteRescaleEven c (u • (word.map TaylorTrimLeg.field).prod)) g ≤
      if jetPoint g ∈ taylorWordGridSupport word then ‖c^(word.length / 2) * u‖ *
        wordWeight L k κ ρ word else 0 := by
  classical
  let T := Finset.univ.image (fun i : Fin word.length => (word.get i).index)
  refine (mass_word_le_on_indices L k κ hρ word u c g).trans ?_
  by_cases hg : g ∈ T
  · have hi : T.image jetPoint = taylorWordGridSupport word := by
      simpa only [Function.id_comp, Finset.image_id] using word_support_image word id
    have hp := hi ▸ Finset.mem_image_of_mem jetPoint hg
    rw [ite_eq_left hg, ite_eq_left hp]
  · rw [ite_eq_right hg]
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (wordWeight_nonneg L k κ hρ _)
    · exact le_rfl

private theorem basisWord_length (S : Finset G) :
    (taylorTrimBasisWord S).length = S.card := by simp [taylorTrimBasisWord]

private theorem basisWord_support (S : Finset G) :
    taylorWordGridSupport (taylorTrimBasisWord S) = S.image jetPoint := by
  classical
  unfold taylorWordGridSupport taylorTrimBasisWord
  rw [List.map_ofFn]
  ext x
  simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨S.orderEmbOfFin rfl i, S.orderEmbOfFin_mem rfl i, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(S.orderIsoOfFin rfl).symm ⟨i, hi⟩,
      congrArg (jetPoint ∘ Subtype.val) ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩

private theorem basisWord_weight (L : ℝ) (k : ℕ) (κ ρ : ℝ) (S : Finset G) :
    wordWeight L k κ ρ (taylorTrimBasisWord S) = monomialWeight L k κ ρ S := by
  symm
  apply wordWeight_eq
  rw [taylorTrimBasisWord_prod, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

private theorem jetPoint_fiber_card_le (x : Fin N × Fin N) :
    (Finset.univ.filter (fun g : G => jetPoint g = x)).card ≤
      Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) := by
  classical
  let label (g : G) := (taylorJetEquiv N).symm (genSite g)
  let f (g : G) : Bool × (ℤˣ × TaylorJetOrder) := (genBlack g, (label g).1.2, (label g).2)
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
  intro i hi j hj hij
  have hb : genBlack i = genBlack j := congrArg Prod.fst hij
  have hs : label i = label j := by
    apply Prod.ext
    · exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
        (congrArg (fun a : Bool × (ℤˣ × TaylorJetOrder) => a.2.1) hij)
    · exact congrArg (fun a : Bool × (ℤˣ × TaylorJetOrder) => a.2.2) hij
  have hg : genSite i = genSite j := (taylorJetEquiv N).symm.injective hs
  apply Fin.ext
  by_cases hi' : i.val < taylorJetDim N
  · have hj' : j.val < taylorJetDim N := by simpa [genBlack, hi'] using hb.symm
    simpa [genSite, hi', hj'] using congrArg Fin.val hg
  · have hj' : ¬ j.val < taylorJetDim N := by simpa [genBlack, hi'] using hb.symm
    have hh := congrArg Fin.val hg
    simp only [genSite, hi', hj', dite_false] at hh
    omega

private theorem sum_pinned_grid_mass_le (L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Y : Algebra (taylorJetDim N)) (δ : ℝ)
    (hY : ∀ g, mass L k κ ρ Y g ≤ δ) (x : Fin N × Fin N) :
    let A (S : Finset G) := ‖(monomialBasis (taylorJetDim N)).repr Y S‖ *
      monomialWeight L k κ ρ S
    (∑ S ∈ Finset.univ.filter (fun S : Finset G => x ∈ S.image jetPoint), A S) ≤
      Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * δ := by
  classical
  dsimp only
  let A (S : Finset G) := ‖(monomialBasis (taylorJetDim N)).repr Y S‖ *
      monomialWeight L k κ ρ S
  let f := Finset.univ.filter (fun g : G => jetPoint g = x)
  have hA (S) : 0 ≤ A S := mul_nonneg (norm_nonneg _) (monomialWeight_nonneg L k κ hρ S)
  have hδ : 0 ≤ δ := by
    cases isEmpty_or_nonempty G with
    | inl hempty =>
      -- A grid point provides a label even on the singleton grid.
      exact (hempty.false (TaylorTrimLeg.index (⟨false, ((x, 1), (0, 0))⟩ : TaylorTrimLeg N))).elim
    | inr hnon =>
      obtain ⟨g⟩ := hnon
      exact (Finset.sum_nonneg fun S _ => hA S).trans (hY g)
  calc
    _ ≤ ∑ S : Finset G, ∑ g ∈ f, if g ∈ S then A S else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun S _ => ?_
      split_ifs with hx
      · obtain ⟨g, hg, hgx⟩ := Finset.mem_image.mp hx
        have hgf : g ∈ f := by simp [f, hgx]
        have hle := Finset.single_le_sum (f := fun g => if g ∈ S then A S else 0)
          (fun i (_ : i ∈ f) => by split_ifs <;> simp_all only [le_refl]) hgf
        simpa only [ite_eq_left hg] using hle
      · exact Finset.sum_nonneg fun g _ => by split_ifs <;> simp_all only [le_refl]
    _ = ∑ g ∈ f, mass L k κ ρ Y g := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
    _ ≤ (f.card : ℝ) * δ := by
      simpa using (Finset.sum_le_sum fun g (_ : g ∈ f) => hY g)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jetPoint_fiber_card_le x)) hδ

private theorem patchList_length_le {word : List (TaylorTrimLeg N)}
    {ps : List (TaylorTrimPatch N)} (hp : taylorTrimPatches word = some ps) : ps.length ≤ 3 := by
  match word with
  | [] | [_] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp_all [taylorTrimPatches]
  | [a, b] =>
    simp only [taylorTrimPatches] at hp
    split_ifs at hp <;> simp_all <;> subst ps <;> simp
  | [a, b, d, e] =>
    simp only [taylorTrimPatches] at hp
    split_ifs at hp <;> simp_all <;> subst ps <;> simp

private noncomputable def patchScalar (c0 L : ℝ) (k : ℕ) (p : TaylorTrimPatch N)
    (j : Fin N × Fin N) (i : Fin 3) : ℂ :=
  let x := samplePoint L N p.anchor.point
  let d := nearestTaylorDisplacement L (p.anchor.displacement L p.moved)
  p.sign L * p.anchor.liftSign L p.moved *
    p.replacement.row c0 L N k p.moved.plus x d j *
      p.replacement.direction p.moved.plus d i

private theorem patch_word_pin (p : TaylorTrimPatch N) (j : Fin N × Fin N) (i : Fin 3)
    (x : Fin N × Fin N) (hx : x ∈ taylorWordGridSupport (p.word j i)) :
    x ∈ taylorWordGridSupport p.sourceWord ∨ j = x := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  rcases p.point_mem_of_mem_word j i a ha with h | h
  · exact Or.inl (List.mem_toFinset.mpr h)
  · exact Or.inr h.symm

private theorem patchList_mass_le (c0 L : ℝ) (k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ζ u : ℂ) (g : G) (word : List (TaylorTrimLeg N))
    (ps : List (TaylorTrimPatch N)) (hp : taylorTrimPatches word = some ps)
    (anchor : Fin N × Fin N) (ha : ∀ p ∈ ps, p.anchor.point = anchor)
    (K : ℝ) (hK : 0 ≤ K)
    (hterm : ∀ p ∈ ps, ∀ j i, ‖ζ⁻¹ ^ ((p.word j i).length / 2) * (u * patchScalar c0 L k p j i)‖ *
      wordWeight L (k+1) κ ρ (p.word j i) ≤
        K * (‖u‖ * wordWeight L k κ (7 * ρ / 8) word) *
          taylorAnchorKernel (κ / 16) (L / 2^(k+1)) N
            (samplePoint (L / 2^(k+1)) N p.anchor.point) j) :
    mass L (k+1) κ ρ
      (siteRescaleEven ζ⁻¹ (u • (ps.map (fun p => p.value c0 L k)).sum)) g ≤
      ∑ j, if jetPoint g ∈ taylorWordGridSupport word ∨ j = jetPoint g then
        (9 * K) * (‖u‖ * wordWeight L k κ (7 * ρ / 8) word) *
          taylorAnchorKernel (κ / 16) (L / 2^(k+1)) N
            (samplePoint (L / 2^(k+1)) N anchor) j else 0 := by
  classical
  let A := ‖u‖ * wordWeight L k κ (7 * ρ / 8) word
  let C (j : Fin N × Fin N) := if jetPoint g ∈ taylorWordGridSupport word ∨ j = jetPoint g then
    K * A * taylorAnchorKernel (κ / 16) (L / 2^(k+1)) N
      (samplePoint (L / 2^(k+1)) N anchor) j else 0
  have hC (j) : 0 ≤ C j := by
    dsimp only [C]
    split_ifs
    · exact mul_nonneg (mul_nonneg hK (mul_nonneg (norm_nonneg _)
        (wordWeight_nonneg _ _ _ (by positivity) _))) (by unfold taylorAnchorKernel; positivity)
    · exact le_rfl
  have hlist : (ps.map (fun p => p.value c0 L k)).sum = ∑ a : Fin ps.length, (ps.get a).value c0 L k := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  calc
    _ ≤ ∑ a : Fin ps.length, ∑ j : Fin N × Fin N, ∑ i : Fin 3, C j := by
      rw [hlist, Finset.smul_sum, map_sum]
      apply (mass_sum_le _ _ _ _ _ hρ _).trans
      refine Finset.sum_le_sum fun a _ => ?_
      let p := ps.get a
      change mass L (k+1) κ ρ (siteRescaleEven ζ⁻¹ (u • p.value c0 L k)) g ≤ _
      rw [p.value_eq_sum c0 L k]
      simp only [Finset.smul_sum, map_sum, smul_smul]
      apply (mass_sum_le _ _ _ _ _ hρ _).trans
      refine Finset.sum_le_sum fun j _ => (mass_sum_le _ _ _ _ _ hρ _).trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      apply (mass_word_le L (k+1) κ hρ (p.word j i) (u * patchScalar c0 L k p j i) ζ⁻¹ g).trans
      by_cases hout : jetPoint g ∈ taylorWordGridSupport (p.word j i)
      · have hs := (taylorTrimPatch_support word ps hp p (List.get_mem _ _) j i).1
        have hin := patch_word_pin p j i (jetPoint g) hout
        rw [hs] at hin
        unfold C
        rw [ite_eq_left hout, ite_eq_left hin, ← ha p (List.get_mem _ _)]
        exact hterm p (List.get_mem _ _) j i
      · rw [ite_eq_right hout]
        exact hC j
    _ = ∑ j, ((ps.length : ℝ) * 3) * C j := by
      rw [Finset.sum_comm]
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hplen : (ps.length : ℝ) ≤ 3 := by exact_mod_cast patchList_length_le hp
      calc
        _ ≤ 9 * C j := mul_le_mul_of_nonneg_right (by linarith) (hC j)
        _ = _ := by dsimp only [C, A]; split_ifs <;> ring

private theorem patch_anchor_eq_head {p : TaylorTrimPatch N} {word : List (TaylorTrimLeg N)}
    (h : p.sourceWord = word) :
    word.head?.map TaylorTrimLeg.point = some p.anchor.point := by
  rw [← h]
  rfl

private theorem patch_activity_bound (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
        ∀ {N : ℕ}, 0 < N → ∀ (word : List (TaylorTrimLeg N))
        (ps : List (TaylorTrimPatch N)), taylorTrimPatches word = some ps →
        ∀ p ∈ ps, ∀ (j : Fin N × Fin N) (i : Fin 3) (u ζ : ℂ), ‖ζ - 1‖ ≤ 1 / 96 →
        ∀ ρ : ℝ, 0 ≤ ρ →
        ‖ζ⁻¹ ^ ((p.word j i).length / 2) * (u * patchScalar c0 L k p j i)‖ *
          wordWeight L (k+1) κ ρ (p.word j i) ≤
          K * (‖u‖ * wordWeight L k κ (7 * ρ / 8) word) *
            taylorAnchorKernel (κ / 16) (L / 2^(k+1)) N
              (samplePoint (L / 2^(k+1)) N p.anchor.point) j := by
  obtain ⟨κmax, hκmax, h⟩ := taylorTrimPatch_weightedCoefficient_le_of_mem c0 hc
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨K, hK, h⟩ := h κ hκ
  refine ⟨K, hK, ?_⟩
  intro k L hL N hN word ps hp p hmem j i u ζ hζ ρ hρ
  have hh := h k hL hN word ps hp p hmem j i u ζ hζ ρ hρ
  have hlen : (p.word j i).length = word.length :=
    (p.length_word j i).trans (congrArg List.length (taylorTrimPatch_support word ps hp p hmem j i).1)
  dsimp only at hh
  unfold wordWeight patchScalar
  rw [hlen, norm_mul]
  convert hh using 1 <;> ring

private theorem mass_basis (L : ℝ) (k : ℕ) (κ ρ : ℝ) (u : ℂ) (S : Finset G) (g : G) :
    mass L k κ ρ (u • monomialBasis (taylorJetDim N) S) g =
      if g ∈ S then ‖u‖ * monomialWeight L k κ ρ S else 0 := by
  classical
  unfold mass
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  by_cases h : g ∈ S
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem S (by simp [h])]
    · simp
    · intro T _ hTS
      simp [Ne.symm hTS]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hST : S ≠ T := fun he => h (he ▸ (Finset.mem_filter.mp hT).2)
    simp [hST]

private theorem mass_rescale_basis_le (L : ℝ) (hL : 0 < L) (k : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (u : ℂ) (S : Finset G) (g : G) :
    mass L (k+1) κ ρ (siteRescaleEven ζ⁻¹ (u • monomialBasis (taylorJetDim N) S)) g ≤
      4 * (if g ∈ S then ‖u‖ * monomialWeight L k κ (7 * ρ / 8) S else 0) := by
  rw [← mass_basis]
  have h := taylorJetDiameterPhysicalActivity_halve_valence_le hL N k hκ hρ ζ hζ
    (u • monomialBasis (taylorJetDim N) S) g
  have hρ' : 0 ≤ 7 * ρ / 8 := by positivity
  rw [← ofReal_mass _ _ _ hρ, ← ofReal_mass _ _ _ hρ',
    ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
  have hp : 0 ≤ 4 * mass L k κ (7 * ρ / 8) (u • monomialBasis (taylorJetDim N) S) g := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun T _ =>
      mul_nonneg (norm_nonneg _) (monomialWeight_nonneg _ _ _ hρ' _))
  exact (ENNReal.ofReal_le_ofReal_iff hp).mp h

private noncomputable def basisAnchor (x : Fin N × Fin N) (S : Finset G) : Fin N × Fin N :=
  ((taylorTrimBasisWord S).head?.map TaylorTrimLeg.point).getD x

private noncomputable def basisSupport (x : Fin N × Fin N) (S : Finset G) :
    Finset (Fin N × Fin N) := insert (basisAnchor x S) (S.image jetPoint)

private theorem basisSupport_eq (x : Fin N × Fin N) (S : Finset G) (hS : S ≠ ∅) :
    basisSupport x S = S.image jetPoint := by
  apply Finset.insert_eq_of_mem
  have hn : taylorTrimBasisWord S ≠ [] := by
    intro he
    have hl := congrArg List.length he
    exact hS (Finset.card_eq_zero.mp (by simpa only [basisWord_length, List.length_nil] using hl))
  rw [← basisWord_support]
  obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hn
  simp [basisAnchor, hbs, taylorWordGridSupport]

private noncomputable def basisMass (L : ℝ) (k : ℕ) (κ ρ : ℝ) (u : ℂ) (S : Finset G) : ℝ :=
  ‖u‖ * monomialWeight L k κ ρ S

private noncomputable def patchMass (L : ℝ) (k : ℕ) (κ ρ K : ℝ) (u : ℂ)
    (S : Finset G) : ℝ := if S = ∅ then 0 else (9 * K) * basisMass L k κ ρ u S

private theorem patchMass_nonneg (L : ℝ) (k : ℕ) (κ : ℝ) {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (u : ℂ) (S : Finset G) : 0 ≤ patchMass L k κ ρ K u S := by
  unfold patchMass basisMass
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (monomialWeight_nonneg L k κ hρ S))

private theorem sum_patchMass_le (L : ℝ) (k : ℕ) (κ : ℝ) {ρ K : ℝ}
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (Y : Algebra (taylorJetDim N)) (δ : ℝ)
    (hY : ∀ g, mass L k κ ρ Y g ≤ δ) (x y : Fin N × Fin N) :
    (∑ S ∈ Finset.univ.filter (fun S => y ∈ basisSupport x S),
      patchMass L k κ ρ K ((monomialBasis (taylorJetDim N)).repr Y S) S) ≤
        (9 * K * Fintype.card (Bool × (ℤˣ × TaylorJetOrder))) * δ := by
  classical
  let u (S : Finset G) := (monomialBasis (taylorJetDim N)).repr Y S
  have h :
      (∑ S ∈ Finset.univ.filter (fun S => y ∈ basisSupport x S), patchMass L k κ ρ K (u S) S) =
        (9 * K) * ∑ S ∈ Finset.univ.filter (fun S : Finset G => y ∈ S.image jetPoint),
          basisMass L k κ ρ (u S) S := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst S
      simp [patchMass]
    · simp only [basisSupport_eq x S hS, patchMass, hS, ite_false]
  change (∑ S ∈ Finset.univ.filter (fun S => y ∈ basisSupport x S),
    patchMass L k κ ρ K (u S) S) ≤ _
  rw [h, mul_assoc (9 * K) _ δ]
  exact mul_le_mul_of_nonneg_left (sum_pinned_grid_mass_le L k κ hρ Y δ hY y)
    (show 0 ≤ 9 * K by positivity)

private noncomputable def patchCost (L : ℝ) (k : ℕ) (κ ρ K : ℝ) (u : ℂ)
    (x : Fin N × Fin N) (S : Finset G) (j : Fin N × Fin N) : ℝ :=
  let ℓ := L / (2 : ℝ) ^ (k+1)
  patchMass L k κ ρ K u S * taylorAnchorKernel (κ / 16) ℓ N (samplePoint ℓ N (basisAnchor x S)) j

private theorem basis_remainder_mass_le (c0 L : ℝ) (hL : 0 < L) (k : ℕ) {κ ρ K : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (u : ℂ) (S : Finset G) (g : G)
    (hterm : ∀ ps, taylorTrimPatches (taylorTrimBasisWord S) = some ps →
      ∀ p ∈ ps, ∀ j i, ‖ζ⁻¹ ^ ((p.word j i).length / 2) * (u * patchScalar c0 L k p j i)‖ *
        wordWeight L (k+1) κ ρ (p.word j i) ≤
        K * (‖u‖ * wordWeight L k κ (7 * ρ / 8) (taylorTrimBasisWord S)) *
          taylorAnchorKernel (κ / 16) (L / 2^(k+1)) N
            (samplePoint (L / 2^(k+1)) N p.anchor.point) j) :
    let x := jetPoint g
    mass L (k+1) κ ρ (siteRescaleEven ζ⁻¹ (u • (taylorTrimWord c0 L k (taylorTrimBasisWord S)).2)) g ≤
      4 * (if g ∈ S then basisMass L k κ (7 * ρ / 8) u S else 0) +
        ∑ j, if x ∈ basisSupport x S ∨ j = x then patchCost L k κ (7 * ρ / 8) K u x S j else 0 := by
  classical
  dsimp only
  let x := jetPoint g
  let w := taylorTrimBasisWord S
  have hρ' : 0 ≤ 7 * ρ / 8 := by positivity
  rw [taylorTrimWord_remainder_eq_patches]
  cases hp : taylorTrimPatches w with
  | none =>
    change mass L (k+1) κ ρ
      (siteRescaleEven ζ⁻¹ (u • ((taylorTrimBasisWord S).map TaylorTrimLeg.field).prod)) g ≤ _
    rw [taylorTrimBasisWord_prod]
    apply (mass_rescale_basis_le L hL k κ ρ hκ hρ ζ hζ u S g).trans
    apply le_add_of_nonneg_right
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (patchMass_nonneg L k κ hρ' hK u S) (by unfold taylorAnchorKernel; positivity)
    · exact le_rfl
  | some ps =>
    by_cases hS : S = ∅
    · subst S
      have hw : w = [] := by simp [w, taylorTrimBasisWord]
      rw [hw] at hp
      simp [taylorTrimPatches] at hp
      subst ps
      change mass L (k+1) κ ρ (siteRescaleEven ζ⁻¹ (u • (List.nil : List (Algebra (taylorJetDim N))).sum)) g ≤ _
      simp [mass, patchCost, patchMass]
    · have hb := patchList_mass_le c0 L k κ hρ ζ u g w ps hp (basisAnchor x S)
        (fun p hp' => by
          have hh := patch_anchor_eq_head (taylorTrimPatch_support w ps hp p hp' x 0).1
          simp only [basisAnchor, ← show w = taylorTrimBasisWord S from rfl, hh,
            Option.getD_some]) K hK (hterm ps hp)
      have hs : taylorWordGridSupport w = basisSupport x S :=
        (basisWord_support S).trans (basisSupport_eq x S hS).symm
      rw [hs, show wordWeight L k κ (7 * ρ / 8) w = _ from basisWord_weight _ _ _ _ S] at hb
      apply hb.trans
      simp only [patchCost, patchMass, hS, ite_false, basisMass]
      apply le_add_of_nonneg_left
      split_ifs
      · exact mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (monomialWeight_nonneg _ _ _ hρ' _))
      · norm_num

/-- The full signed Taylor remainder is bounded in the next-shell
rooted diameter norm, uniformly in the shell, period and grid size.
The smaller input valence base reserves room for field transport. -/
theorem taylorJetDiameterPhysicalActivity_trim_le (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
        ∀ {N : ℕ}, 0 < N → (L / (2 : ℝ)^(k+1)) / N ≤ H →
        ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        ∀ (Y : Algebra (taylorJetDim N)) (δ : ℝ), 0 ≤ δ →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) Y g ≤ ENNReal.ofReal δ) →
        ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
          (siteRescaleEven ζ⁻¹ (taylorTrimLinear c0 L k false Y)) g ≤ ENNReal.ofReal (B * δ) := by
  classical
  obtain ⟨κmax, hκmax, hterm⟩ := patch_activity_bound c0 hc
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨K, hK, hterm⟩ := hterm κ hκ
  obtain ⟨C, hC, hpinned⟩ := sum_pinned_taylorAnchorKernel_le
    (a := κ / 16) (by linarith [hκ.1]) hH
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  refine ⟨4 + (9 * K * D) * C, by dsimp [D]; positivity, ?_⟩
  intro k L hL N hN hm ρ hρ ζ hζ Y δ hδ hY g
  have hL' : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hρ' : 0 ≤ 7 * ρ / 8 := by positivity
  have hmass (p : Fin (2 * taylorJetDim N)) : mass L k κ (7 * ρ / 8) Y p ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ).mp ((ofReal_mass L k κ hρ' Y p).trans_le (hY p))
  rw [← ofReal_mass _ _ _ hρ]
  apply ENNReal.ofReal_le_ofReal
  let x := jetPoint g
  let u (S : Finset (Fin (2 * taylorJetDim N))) := (monomialBasis (taylorJetDim N)).repr Y S
  let A (S : Finset (Fin (2 * taylorJetDim N))) := basisMass L k κ (7 * ρ / 8) (u S) S
  let cost (S : Finset (Fin (2 * taylorJetDim N))) := patchCost L k κ (7 * ρ / 8) K (u S) x S
  have hpatchsum := hpinned (ℓ := L / (2 : ℝ)^(k+1)) (by positivity) hN hm
    (basisSupport x) (basisAnchor x) (fun S => Finset.mem_insert_self _ _)
    (fun S => patchMass L k κ (7 * ρ / 8) K (u S) S)
    (fun S => patchMass_nonneg L k κ hρ' hK.le (u S) S)
    cost ((9 * K * D) * δ) (sum_patchMass_le L k κ hρ' hK.le Y δ hmass x) (fun _ _ => le_rfl) x
  let rem (S : Finset (Fin (2 * taylorJetDim N))) :=
    siteRescaleEven ζ⁻¹ (u S • (taylorTrimWord c0 L k (taylorTrimBasisWord S)).2)
  have hy : siteRescaleEven ζ⁻¹ (taylorTrimLinear c0 L k false Y) = ∑ S, rem S := by
    conv_lhs => rw [← (monomialBasis (taylorJetDim N)).sum_repr Y]
    simp only [map_sum, map_smul, taylorTrimLinear, Module.Basis.constr_basis, Bool.false_eq_true,
      ite_false, u, rem]
  rw [hy]
  calc
    _ ≤ ∑ S, (4 * (if g ∈ S then A S else 0) + ∑ j, if x ∈ basisSupport x S ∨ j = x
        then cost S j else 0) := by
      apply (mass_sum_le _ _ _ _ _ hρ _).trans
      refine Finset.sum_le_sum fun S _ => ?_
      exact basis_remainder_mass_le c0 L hL' k hκ.1.le hρ hK.le ζ hζ (u S) S g
        (fun ps hp p hp' j i => hterm k hL hN (taylorTrimBasisWord S) ps hp p hp' j i (u S) ζ hζ ρ hρ)
    _ = 4 * mass L k κ (7 * ρ / 8) Y g +
        ∑ S, ∑ j, if x ∈ basisSupport x S ∨ j = x then cost S j else 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass, Finset.sum_filter]
      rfl
    _ ≤ _ := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left (hmass g) (by norm_num : (0 : ℝ) ≤ 4)) hpatchsum
      linarith only [hh]

end TiltedIsing.Impl.Reference.GMT20Parameters
