-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksRootMass
import Mathlib.Tactic

/-! # Field and vacuum colour masses -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

variable [LinearOrder FieldOccurrence]
variable {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d) (a₀ c₀ a c D : Pos) {R ρ : ℝ≥0}
variable (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
variable {κ s c₁ g : ℝ} (G : JetKernelTreeShellControl (pairing T) κ s c₁ g)
variable (hs₁ : s ≤ 1) (hD : 4 * max 1 c.val * max 1 (Real.sqrt g) ≤ D.val)
variable (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (hk : ∀ u v, k u v = k v u)
variable (hC : ∀ b w : JetLeg × Pt,
  ENNReal.ofReal (‖(pairing T).value b w‖ *
    Real.exp (2*a.val*occurrenceEdgeCost (correctionSite b).1 (correctionSite w).1)) ≤
      k (correctionSite b).1 (correctionSite w).1)
variable (root : FieldOccurrence)

/-- The rooted term with the doubled spatial rate and the lifted line weight. -/
@[expose] noncomputable def correctionRootedPattern (a D : Pos) (ρ : ℝ≥0)
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (root : FieldOccurrence)
    {r : ℕ} (p : Fin (r+1) → CorrectionPattern) : ℝ≥0∞ :=
  if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
    firstTreePatternTupleWeight correctionPatternSupport
      (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ)
      (fun u v => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)) p else 0

include hR hW G hs₁ hD hk hC in
private theorem datum_sector_mass_le
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (heven : ∀ v, Even (f.words v).length)
    (deg : Fin (r+1) → ℕ) (hd : ∀ v, (f.words v).length = deg v + 2)
    (mask : (v : Fin (r+1)) → (Fin (f.words v).length → JetLeg) → Prop)
    (hinner : ∀ (α : Fin n → JetLeg) (x : Fin n → Pt) (l : SourceWord)
        (owner : Fin l.length → Fin (r+1)),
      (firstBulkSourceMarkedSupport (Finset.univ.image
        fun i => (correctionSite (α i, x i)).1) (counts l.get)).Nonempty →
      Summable (fun z : Fin (q+q) → JetLeg × Pt =>
        ‖jetKernelOneStepInputProduct f
          (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)))
          (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant f (jetKernelOneStepCovariance (pairing T).value z)‖)) :
    (∏ i, (4 : ℝ≥0∞) ^ (deg i + 2)) *
      correctionSectorMass a c ρ root n (fun _ e z =>
        allocate (List.ofFn e) (input T) (fun K =>
          jetKernelOneStepAlternatingContraction f (pairing T).value
            (sourceRGRawMaskedInput f mask K) (Prod.fst ∘ z) (Prod.snd ∘ z))) ≤
      ∑' (y : (i : Fin (r+1)) → Fin (deg i + 2) → JetLeg × Pt)
        (μ : Fin (r+1) → FirstBulkSourceMultiIndex),
        correctionRootedPattern T a D ρ k root (fun i => ⟨deg i + 2, y i, μ i⟩) := by
  have h := correctionDatum_mass_le_of_inner_summable T a₀ c₀ a c D (ρ := ρ)
    hR hW G hs₁ hD f heven mask k hk hC root hinner
  have hcast : ENNReal.ofReal (∏ i, (4 : ℝ) ^ (f.words i).length) =
      ∏ i, (4 : ℝ≥0∞) ^ (deg i + 2) := by
    rw [ENNReal.ofReal_prod_of_nonneg]
    · simp [ENNReal.ofReal_pow, hd]
    · intro i _
      positivity
  rw [← hcast, correctionSectorMass_mul _ _ _ _ _ _ _ (by positivity)]
  have heq : (fun i => (f.words i).length) = fun i => deg i + 2 := funext hd
  unfold correctionRootedPattern
  exact h.trans_eq (congrArg (fun deg' => ∑' (y : (i : Fin (r+1)) → Fin (deg' i) → JetLeg × Pt)
    (μ : Fin (r+1) → FirstBulkSourceMultiIndex), correctionRootedPattern T a D ρ k root (fun i => ⟨deg' i, y i, μ i⟩)) heq)

/-- The retained coefficient of one raw colour contraction is its complete
sector, and every other field degree vanishes. -/
theorem correctionField_sector_eq
    {r : ℕ} (g : JetKernelOneStepPairingData T.outer.shell.p)
    (b : JetKernelOneStepColorDatum r) (e : SourceWord) (n : ℕ)
    (z : Fin n → JetLeg × Pt) :
    allocate e (input T) (fun K => sourceRGRawColorContraction g r b K n
      (Prod.fst ∘ z) (Prod.snd ∘ z)) =
    if h : n = b.external then
      allocate e (input T) (fun K => jetKernelOneStepAlternatingContraction b.family
        g.value (sourceRGRawMaskedInput b.family b.mask K)
        (Prod.fst ∘ z ∘ Fin.cast h.symm) (Prod.snd ∘ z ∘ Fin.cast h.symm)) else 0 := by
  by_cases h : n = b.external
  · subst n
    rw [dite_eq_left rfl]
    congr 1
    funext K
    change sourceRGRawSector (n := b.external)
      (jetKernelOneStepAlternatingContraction b.family g.value
        (sourceRGRawMaskedInput b.family b.mask K)) b.external (Prod.fst ∘ z) (Prod.snd ∘ z) = _
    rw [sourceRGRawSector, dite_eq_left (show b.external = b.external from rfl)]
    rfl
  · rw [dite_eq_right h]
    have hz (K : Fin r → Raw) :
        sourceRGRawColorContraction g r b K n (Prod.fst ∘ z) (Prod.snd ∘ z) = 0 := by
      change sourceRGRawSector (n := b.external)
        (jetKernelOneStepAlternatingContraction b.family g.value
          (sourceRGRawMaskedInput b.family b.mask K)) n (Prod.fst ∘ z) (Prod.snd ∘ z) = 0
      exact dite_eq_right h
    simp only [allocate, hz, mul_zero, Finset.sum_const_zero]

variable (hinner : ∀ {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)),
  (∀ v, Even (f.words v).length) →
  ∀ (α : Fin n → JetLeg) (x : Fin n → Pt) (l : SourceWord)
    (owner : Fin l.length → Fin (r+1))
    (mask : (v : Fin (r+1)) → (Fin (f.words v).length → JetLeg) → Prop),
    (firstBulkSourceMarkedSupport (Finset.univ.image
      fun i => (correctionSite (α i, x i)).1) (counts l.get)).Nonempty →
    Summable (fun z : Fin (q+q) → JetLeg × Pt =>
      ‖jetKernelOneStepInputProduct f
        (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)))
        (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant f (jetKernelOneStepCovariance (pairing T).value z)‖))

include hR hW G hs₁ hD hk hC hinner in
/-- The literal raw colour contractions, summed over every retained field degree
at a fixed arity, are bounded by the complete rooted pattern sum. -/
theorem correctionFieldColor_mass_le_of_inner_summable (r : ℕ) :
    (∑' b : JetKernelOneStepColorDatum (r+1), ∑' n,
      correctionSectorMass a c ρ root n (fun _ e z =>
        allocate (List.ofFn e) (input T) (fun K =>
          sourceRGRawColorContraction (pairing T) (r+1) b K n (Prod.fst ∘ z) (Prod.snd ∘ z)))) ≤
      ∑' p : Fin (r+1) → CorrectionPattern, correctionRootedPattern T a D ρ k root p := by
  refine correctionColor_mass_le_of_datum_mass (fun b => b.degree)
    correctionFieldColor_fibre _ _ fun b => ?_
  have heven (i : Fin (r+1)) : Even (b.family.words i).length := by
    rw [b.length]
    exact b.even i
  have h := datum_sector_mass_le T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD k hk hC root
    b.family heven b.degree b.length b.mask (fun α x l owner => hinner b.family heven α x l owner b.mask)
  rw [tsum_eq_single b.external]
  · simp only [correctionSectorMass, correctionField_sector_eq T, dite_true, Fin.cast_refl,
      Function.comp_id]
    exact h
  · intro n hn
    simp [correctionSectorMass, correctionField_sector_eq T, hn]

/-- Degree-zero tuples supply the contracted vacuum with its literal empty
exterior word. Positive source words have no pin on the first child. -/
private theorem vacuum_sector_eq
    {r q n : ℕ} (g : JetKernelOneStepPairingData T.outer.shell.p)
    (f : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (mask : (v : Fin r) → (Fin (f.words v).length → JetLeg) → Prop)
    (hn : n = 0) :
    correctionSectorMass a c ρ root n (fun _ e z =>
      allocate (List.ofFn e) (input T) (fun K =>
        jetKernelOneStepAlternatingContraction f g.value
          (sourceRGRawMaskedInput f mask K) (Prod.fst ∘ z) (Prod.snd ∘ z))) =
      ∑' (m : ℕ) (e : Fin m → CoefficientRgEdge),
        ENNReal.ofReal (‖allocate (List.ofFn e) (input T) (fun K =>
          jetKernelOneStepAlternatingContraction f g.value
            (sourceRGRawMaskedInput f mask K)
            (fun i => (Fin.cast hn i).elim0) (fun i => (Fin.cast hn i).elim0))‖ *
          correctionRootWeight a c ρ root (fun i : Fin 0 => i.elim0) e) := by
  subst n
  unfold correctionSectorMass
  refine tsum_congr fun m => tsum_congr fun e => ?_
  rw [tsum_fintype, Fintype.sum_unique]
  have hz : (default : Fin 0 → JetLeg × Pt) = fun i => i.elim0 := Subsingleton.elim _ _
  have ha : (Prod.fst ∘ (default : Fin 0 → JetLeg × Pt)) =
      (fun i : Fin 0 => (Fin.cast rfl i).elim0) := Subsingleton.elim _ _
  have hp : (Prod.snd ∘ (default : Fin 0 → JetLeg × Pt)) =
      (fun i : Fin 0 => (Fin.cast rfl i).elim0) := Subsingleton.elim _ _
  dsimp only
  rw [ha, hp, hz]

include hR hW G hs₁ hD hk hC hinner in
/-- All vacuum colours at fixed arity are paid by the same rooted expansion. -/
theorem correctionVacuumColor_mass_le_of_inner_summable (r : ℕ) :
    (∑' b : SourceRGVacuumColorDatum (r+1), ∑' (m : ℕ) (e : Fin m → CoefficientRgEdge),
      ENNReal.ofReal (‖allocate (List.ofFn e) (input T)
        (sourceRGVacuumContraction (pairing T) (r+1) b)‖ *
        correctionRootWeight a c ρ root (fun i : Fin 0 => i.elim0) e)) ≤
      ∑' p : Fin (r+1) → CorrectionPattern, correctionRootedPattern T a D ρ k root p := by
  refine correctionColor_mass_le_of_datum_mass (fun b => b.degree)
    correctionVacuumColor_fibre _ _ fun b => ?_
  have heven (i : Fin (r+1)) : Even (b.family.words i).length := by
    rw [b.length]
    exact b.even i
  have h := datum_sector_mass_le T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD k hk hC root
    b.family heven b.degree b.length b.mask (fun α x l owner => hinner b.family heven α x l owner b.mask)
  rw [vacuum_sector_eq T a c root (pairing T) b.family b.mask b.vacuum] at h
  unfold sourceRGVacuumContraction
  exact h

private theorem allocate_single {e : SourceWord} (U : SourceWord → Raw) (row : (Fin 1 → Raw) → ℂ) :
    allocate e U row = row (fun _ => U e) := by
  have hs (f : Fin e.length → Fin 1) (i : Fin 1) : subword e f i = e := by
    unfold subword
    have he : ∀ k, f k = i := fun _ => Subsingleton.elim _ _
    simp only [List.ofFn_eq_map, List.filterMap_map, he, ite_true, Function.comp_apply,
      List.filterMap_eq_map']
    rw [← List.ofFn_eq_map, List.ofFn_get]
  simp only [allocate, hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    Fintype.sum_unique]
  have hn : (e.length.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e.length
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

include hR hW G hs₁ hD hk hC hinner in
/-- The canonical self indices inject into the complete arity-one colours.
Their only source allocation returns the original ordered word. -/
theorem correctionSelf_mass_le_of_inner_summable :
    (∑' b : JetKernelOneStepCanonicalSelfIndex, ∑' n,
      correctionSectorMass a c ρ root n (fun _ e z =>
        sourceRGRawColorContraction (pairing T) 1 b.datum (fun _ => input T (List.ofFn e)) n
          (Prod.fst ∘ z) (Prod.snd ∘ z))) ≤
      ∑' p : Fin 1 → CorrectionPattern, correctionRootedPattern T a D ρ k root p := by
  have h := correctionFieldColor_mass_le_of_inner_summable T a₀ c₀ a c D (ρ := ρ)
    hR hW G hs₁ hD k hk hC root hinner 0
  refine le_trans ?_ h
  simpa only [allocate_single] using
    (ENNReal.tsum_comp_le_tsum_of_injective correctionSelfDatum_injective
      (fun b => ∑' n, correctionSectorMass a c ρ root n (fun _ e z =>
        allocate (List.ofFn e) (input T) (fun K =>
          sourceRGRawColorContraction (pairing T) 1 b K n (Prod.fst ∘ z) (Prod.snd ∘ z)))))

include hR hW G hs₁ hD hk hC hinner in
/-- The rooted field contractions at arities at least two use the same
factorial as the production ordered field roots. -/
theorem correctionBranch_mass_le_of_inner_summable (r : ℕ) :
    (∑' b : JetKernelOneStepColorDatum (r+2), ∑' n,
      correctionSectorMass a c ρ root n (fun _ e z => ((r+2).factorial : ℂ)⁻¹ *
        allocate (List.ofFn e) (input T) (fun K =>
          sourceRGRawColorContraction (pairing T) (r+2) b K n (Prod.fst ∘ z) (Prod.snd ∘ z)))) ≤
      (∑' p : Fin (r+2) → CorrectionPattern, correctionRootedPattern T a D ρ k root p) /
        ((r+2).factorial : ℝ≥0∞) := by
  simp only [correctionSectorMass_smul, ENNReal.tsum_mul_left]
  have h := correctionFieldColor_mass_le_of_inner_summable T a₀ c₀ a c D (ρ := ρ)
    hR hW G hs₁ hD k hk hC root hinner (r+1)
  rw [norm_inv, Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right h bot_le

include hR hW G hs₁ hD hk hC hinner in
/-- The full absolute field root mass is bounded by the carry and by the
factorial-weighted rooted pattern series at the same radius. -/
theorem correctionFieldRoots_mass_le_of_inner_summable :
    (∑' i : OrderedFieldRoot, ∑' n,
      correctionSectorMass a c ρ root n (fun _ e z =>
        orderedFieldRoot (pairing T) (input T) (List.ofFn e) i n (Prod.fst ∘ z) (Prod.snd ∘ z))) ≤
      (∑' n, correctionSectorMass a c ρ root n (fun _ e z =>
        input T (List.ofFn e) n (Prod.fst ∘ z) (Prod.snd ∘ z))) +
      ∑' r : ℕ, (∑' p : Fin (r+1) → CorrectionPattern, correctionRootedPattern T a D ρ k root p) /
        ((r+1).factorial : ℝ≥0∞) := by
  rw [ENNReal.summable.tsum_sum ENNReal.summable,
    ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, Fintype.sum_unique,
    ENNReal.tsum_sigma']
  simp only [orderedFieldRoot]
  refine add_le_add le_rfl ?_
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [orderedFieldRoot, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one]
  exact add_le_add
    (correctionSelf_mass_le_of_inner_summable T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD k hk hC root hinner)
    (ENNReal.tsum_le_tsum fun r =>
      correctionBranch_mass_le_of_inner_summable T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD k hk hC root hinner r)

private theorem vacuumRoot_sector_eq (i : Σ r : ℕ, SourceRGVacuumColorDatum (r+1)) :
    correctionSectorMass a c ρ root 0 (fun _ e _ =>
      connectedScalarRoot (pairing T) (input T) (List.ofFn e) i) =
    correctionSectorMass a c ρ root 0 (fun _ e _ =>
      ((i.1+1).factorial : ℂ)⁻¹ * allocate (List.ofFn e) (input T)
        (sourceRGVacuumContraction (pairing T) (i.1+1) i.2)) := by
  unfold correctionSectorMass
  refine tsum_congr fun m => tsum_congr fun e => tsum_congr fun z => ?_
  cases m with
  | zero =>
    have h : correctionOutputSupport z e = ∅ := by
      simp [correctionOutputSupport, counts, firstBulkSourceMarkedSupport]
    simp [correctionRootWeight, h]
  | succ m =>
    have he : List.ofFn e ≠ [] := by
      intro he
      simpa using congrArg List.length he
    simp [connectedScalarRoot, he]

include hR hW G hs₁ hD hk hC hinner in
/-- The rooted mass of the connected vacuum correction, with basing at the
empty word, uses the one-series bound including its arity factorial. -/
theorem correctionVacuumRoots_mass_le_of_inner_summable :
    (∑' i : Σ r : ℕ, SourceRGVacuumColorDatum (r+1),
      correctionSectorMass a c ρ root 0 (fun _ e _ =>
        connectedScalarRoot (pairing T) (input T) (List.ofFn e) i)) ≤
    ∑' r : ℕ, (∑' p : Fin (r+1) → CorrectionPattern, correctionRootedPattern T a D ρ k root p) /
      ((r+1).factorial : ℝ≥0∞) := by
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun r => ?_
  simp only [vacuumRoot_sector_eq T a c root, correctionSectorMass_smul, ENNReal.tsum_mul_left,
    norm_inv, Complex.norm_natCast]
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  have h := correctionVacuumColor_mass_le_of_inner_summable T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD
    k hk hC root hinner r
  refine le_trans ?_ h
  refine ENNReal.tsum_le_tsum fun b => ?_
  unfold correctionSectorMass
  refine le_of_eq (tsum_congr fun m => tsum_congr fun e => ?_)
  rw [tsum_fintype, Fintype.sum_unique]
  have hz : (default : Fin 0 → JetLeg × Pt) = fun i => i.elim0 := Subsingleton.elim _ _
  rw [hz]

end TiltedIsing.Impl.RG.P188
