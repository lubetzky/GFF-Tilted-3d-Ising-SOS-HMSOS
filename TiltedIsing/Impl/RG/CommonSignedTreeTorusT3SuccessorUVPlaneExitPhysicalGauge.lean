-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFastPlaneTags
public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
import Mathlib.Tactic

/-! # The tagged plane raw polynomial does not depend on the black/white gauge

Scaling every black emission coefficient by `u` and every white one by `u⁻¹` does not change the
tagged plane raw polynomial `physicalT3TaggedPlaneFastRaw`. Indeed the weight of every fast history
is multilinear in the emitted vectors of its external slots, and the external slots of a balanced
history carry as many black as white slots, because the retained fast slots are balanced and the
input words contain one black and one white vertex per original edge.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The product of a function over the external slots of a balanced role equals its product over
all slots, when the function equals `u` on fast black slots and `u⁻¹` on fast white slots. -/
theorem firstTreeRole_prod_external_eq_prod {N : ℕ} (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (c : Fin N → ℂ) {u : ℂ} (hu : u ≠ 0)
    (hb : ∀ l, role l = .fastBlack → c l = u) (hw : ∀ l, role l = .fastWhite → c l = u⁻¹) :
    ∏ j, c (firstTreeRoleExternalSlot role h j) = ∏ l, c l := by
  have hinj : Function.Injective (firstTreeRoleExternalSlot role h) := by
    intro i j hij
    have he := congrArg Fin.val ((firstTreeBalancedRoleEnum role h).injective hij)
    apply Fin.ext
    simpa only [Fin.val_natAdd, Nat.add_left_cancel_iff] using he
  have himg : Finset.univ.image (firstTreeRoleExternalSlot role h) =
      Finset.univ.filter (fun l => role l = .external) := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstTreeBalancedRoleEnum_external role h i⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        firstTreeRoleCount, Fintype.card_subtype]
  rw [← Finset.prod_image (f := c) (fun i _ j _ hij => hinj hij), himg]
  have hfib := Finset.prod_fiberwise (Finset.univ : Finset (Fin N)) role c
  have huniv : (Finset.univ : Finset FirstTreeFieldRole) = {.fastBlack, .fastWhite, .external} :=
    rfl
  rw [huniv] at hfib
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton] at hfib
  have h1 : ∏ l ∈ Finset.univ.filter (fun l => role l = .fastBlack), c l =
      u ^ firstTreeRoleCount role .fastBlack := by
    rw [Finset.prod_congr rfl (fun l hl => hb l (Finset.mem_filter.mp hl).2),
      Finset.prod_const, firstTreeRoleCount, Fintype.card_subtype]
  have h2 : ∏ l ∈ Finset.univ.filter (fun l => role l = .fastWhite), c l =
      u⁻¹ ^ firstTreeRoleCount role .fastWhite := by
    rw [Finset.prod_congr rfl (fun l hl => hw l (Finset.mem_filter.mp hl).2),
      Finset.prod_const, firstTreeRoleCount, Fintype.card_subtype]
  rw [h1, h2, h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul] at hfib
  exact hfib

/-- The BBF coordinate entry is multilinear in the emitted vectors of the external slots: scaling
the vector of slot `l` by `c l` scales the entry by the product of `c` over the external slots. -/
theorem torusFirstStepBBFCoordinateEntry_smul_external
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (c : Fin N → ℂ) (U : Finset (Fin (2 * d)))
    (i : TorusFirstStepBBFCoordinateIndex (d := d) a colour) :
    torusFirstStepBBFCoordinateEntry C a colour b w (fun l => c l • e l) U i =
      (∏ j, c (firstTreeRoleExternalSlot (firstTreeChoiceRole colour i.1.val) i.1.property j)) *
        torusFirstStepBBFCoordinateEntry C a colour b w e U i := by
  unfold torusFirstStepBBFCoordinateEntry torusFirstStepBBFCoordinateSummand
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  ring

/-- Every edge of a planar input joins a vertex of colour `true` to one of colour `false`. -/
theorem torusFirstTreesPlanarInput_edge_colours (p : TorusFirstTreesPlanarInput)
    {e : HexVertex × HexVertex} (he : e ∈ p.edges) : e.1.2 = true ∧ e.2.2 = false := by
  have h := p.edges_spec he
  refine ⟨h.2.1, ?_⟩
  rcases h.1 with h₁ | h₂
  · exact h₁.2.1
  · exact False.elim (Bool.false_ne_true (h₂.2.1.symm.trans h.2.1))

/-- The gauge factor of a vertex: `u` on colour `false` (black), `u⁻¹` on colour `true` (white). -/
@[expose] noncomputable def vertexGaugeFactor (u : ℂ) (x : HexVertex) : ℂ := if x.2 then u⁻¹ else u

theorem vertexGaugeFactor_flatMap_prod {u : ℂ} (hu : u ≠ 0)
    (l : List (HexVertex × HexVertex)) (hl : ∀ e ∈ l, e.1.2 = true ∧ e.2.2 = false) :
    ((l.flatMap fun e => [e.1, e.2]).map (vertexGaugeFactor u)).prod = 1 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := hl e (List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [ih fun e' h' => hl e' (List.mem_cons_of_mem _ h')]
    simp [vertexGaugeFactor, he.1, he.2, hu]

/-- The product of the gauge factors over all slots of the bare planar words of a tuple of inputs
is `1`. -/
theorem vertexGaugeFactor_slot_prod {u : ℂ} (hu : u ≠ 0) {k : ℕ}
    (P : Fin (k + 1) → TorusFirstTreesPlanarInput) :
    ∏ l, vertexGaugeFactor u (firstTreeInputSlotLabel (vacuumBarePlanarWords P) l) = 1 := by
  unfold firstTreeInputSlotLabel
  rw [Equiv.prod_comp (firstTreeInputSlotEnum (vacuumBarePlanarWords P))
    (fun s => vertexGaugeFactor u ((vacuumBarePlanarWords P s.1).get s.2))]
  rw [Fintype.prod_sigma]
  apply Finset.prod_eq_one
  intro v _
  have key : ∀ l : List HexVertex,
      ∏ j : Fin l.length, vertexGaugeFactor u (l.get j) = (l.map (vertexGaugeFactor u)).prod := by
    intro l
    rw [← List.prod_ofFn]
    change (List.ofFn (vertexGaugeFactor u ∘ l.get)).prod = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [key (vacuumBarePlanarWords P v)]
  exact vertexGaugeFactor_flatMap_prod hu _ fun e he =>
    torusFirstTreesPlanarInput_edge_colours (P v) (Finset.mem_toList.mp he)

/-- The emission of the gauged Gaussian map is the gauge factor times the plain emission. -/
theorem firstStepGaussianLinearGeneratorMap_gauge_wave {n d : ℕ} (B W : Fin n → Fin d → ℂ)
    {u : ℂ} (loc : HexVertex → Fin n) (x : HexVertex) :
    firstStepGaussianLinearGeneratorMap (fun a j => u * B a j) (fun a j => u⁻¹ * W a j)
      (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
      vertexGaugeFactor u x •
        firstStepGaussianLinearGeneratorMap B W
          (if x.2 then whiteVector (loc x) else blackVector (loc x)) := by
  by_cases hx : x.2
  · simp only [hx, ite_true, firstStepGaussianLinearGeneratorMap_white, vertexGaugeFactor,
      Finset.smul_sum, smul_smul]
  · simp only [hx, ite_false, Bool.false_eq_true, firstStepGaussianLinearGeneratorMap_black,
      vertexGaugeFactor, Finset.smul_sum, smul_smul]

/-- The fast history weight is unchanged if the emission of every black vertex is scaled by `u`
and that of every white vertex by `u⁻¹`. -/
theorem physicalT3PlaneFastHistoryWeight_gauge_of_wave {n d k : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit₁ emit₂ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) {u : ℂ} (hu : u ≠ 0)
    (hgauge : ∀ x : HexVertex, emit₂ (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
      vertexGaugeFactor u x • emit₁ (if x.2 then whiteVector (loc x) else blackVector (loc x)))
    (amp : TorusFirstTreesPlanarInput → ℂ)
    (P : Fin (k + 1) → TorusFirstTreesPlanarInput) (I : Finset (Fin (2 * d)))
    (h : PhysicalFieldBarePlanarHistory P d) :
    physicalT3PlaneFastHistoryWeight C loc emit₂ amp P I h =
      physicalT3PlaneFastHistoryWeight C loc emit₁ amp P I h := by
  unfold physicalT3PlaneFastHistoryWeight
  dsimp only
  have hfun : ((fun x : HexVertex => emit₂ (if x.2 then whiteVector (loc x) else
      blackVector (loc x))) ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords P)) =
      fun l => vertexGaugeFactor u (firstTreeInputSlotLabel (vacuumBarePlanarWords P) l) •
        ((fun x : HexVertex => emit₁ (if x.2 then whiteVector (loc x) else
          blackVector (loc x))) ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords P)) l :=
    funext fun l => hgauge _
  rw [hfun, torusFirstStepBBFCoordinateEntry_smul_external]
  have hprod := firstTreeRole_prod_external_eq_prod
    (firstTreeChoiceRole (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) l).2)
      h.1.val) h.1.property
    (fun l => vertexGaugeFactor u (firstTreeInputSlotLabel (vacuumBarePlanarWords P) l)) hu
    (fun l hl => by
      simp only [firstTreeChoiceRole] at hl
      split_ifs at hl with h1 h2
      · simp only [Bool.not_eq_true'] at h2
        simp [vertexGaugeFactor, h2])
    (fun l hl => by
      simp only [firstTreeChoiceRole] at hl
      split_ifs at hl with h1 h2
      · simp only [Bool.not_eq_true'] at h2
        simp [vertexGaugeFactor, h2])
  rw [hprod, vertexGaugeFactor_slot_prod hu P, one_mul]

/-- The gauged Gaussian emission leaves the fast tag polynomial unchanged. -/
theorem physicalT3PlaneFastTagPolynomial_gauge {ι : Type*} [DecidableEq ι] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n) (B W : Fin n → Fin d → ℂ)
    {u : ℂ} (hu : u ≠ 0) (A : Finset TorusFirstTreesPlanarInput)
    (amp : TorusFirstTreesPlanarInput → ℂ) (tag : TorusFirstTreesPlanarInput → ι) (k : ℕ)
    (I : Finset (Fin (2 * d))) :
    physicalT3PlaneFastTagPolynomial C loc
      (firstStepGaussianLinearGeneratorMap (fun a j => u * B a j) (fun a j => u⁻¹ * W a j)) A amp
        tag k I =
      physicalT3PlaneFastTagPolynomial C loc (firstStepGaussianLinearGeneratorMap B W) A amp tag k
        I := by
  unfold physicalT3PlaneFastTagPolynomial
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun h _ => ?_
  rw [physicalT3PlaneFastHistoryWeight_gauge_of_wave C loc (firstStepGaussianLinearGeneratorMap B W)
    (firstStepGaussianLinearGeneratorMap (fun a j => u * B a j) (fun a j => u⁻¹ * W a j)) hu
    (firstStepGaussianLinearGeneratorMap_gauge_wave B W loc)]

/-- **Gauge invariance.** The tagged plane raw polynomial does not change if the black emission
coefficients are multiplied by `u` and the white ones by `u⁻¹`. -/
theorem physicalT3TaggedPlaneFastRaw_gauge {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n d : ℕ} {p : Fin 2 → ℝ × ℝ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (B W : Fin n → Fin d → ℂ) {u : ℂ} (hu : u ≠ 0) (A : Finset TorusFirstTreesPlanarInput)
    (amp : TorusFirstTreesPlanarInput → ℂ) (tag : TorusFirstTreesPlanarInput → ι) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) :
    physicalT3TaggedPlaneFastRaw C loc
      (firstStepGaussianLinearGeneratorMap (fun a j => u * B a j) (fun a j => u⁻¹ * W a j)) A amp
        tag O sites J =
      physicalT3TaggedPlaneFastRaw C loc (firstStepGaussianLinearGeneratorMap B W) A amp tag O
        sites J := by
  unfold physicalT3TaggedPlaneFastRaw
  simp only [physicalT3PlaneFastTagPolynomial_gauge C loc B W hu]

end TiltedIsing.Impl.RG.Packet3
