-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingPositions
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingChildProfiles
import Mathlib.Tactic

/-! # Principal winding mass on every absolute occurrence of one history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Sum the principal cofactor defect at a fixed labelled source
allocation and Wick history over all labelled occurrence positions.
The child masses retain the original complete relative words and
the absolute anchors of the marked children (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_principalLiftHistoryMass_le_of_childProfiles
    (κ Lmax b lo : ℝ) (hκ : 0 < κ) (hInv : 1 ≤ Lmax)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hlo : 0 < lo) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ κ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
      (N : ℝ), 0 < N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
    ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
    ∀ (k : ℕ) (c₁ cΓ cGram point : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
      SourceRGShellBounds D k κ c₁ cΓ g →
      SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      0 < cGram → cΓ ≤ cGram → 0 < point →
      lo ≤ N * infraredScale D.shell k →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A B : JetLeg × Q[Γ] → H),
    let s := infraredScale D.shell k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l v, J l v = ⟪A l, B v⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ v, ‖B v‖ ≤ 1) →
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    (∀ l v x, ‖G (l, x) (v, 0)‖ * jetKernelOneStepLineWeight (κ + c) s x ≤ point) →
    ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
      (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)), root ∈ pins →
    ∀ (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
      (U : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
        (Fin (a.words i).length → ℤ × ℤ) → ℂ),
      (∀ i ∉ pins, m i = 0) →
      (∀ i ∉ pins, ∀ α x t, ‖U i α (fun j => x j + t)‖ = ‖U i α x‖) →
    let R (i : Fin (r + 1)) :=
      {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
    let profile (i : Fin (r + 1)) (z : R i) :=
      hmsosSampledShell_windingChildProfile (κ + c) s (src i) (U i) z.val
    (∀ (i : pins) z, Summable (profile i.val z)) →
    let mass (i : Fin (r + 1)) (z : R i) :=
      if i ∈ pins then ∑' x, profile i z x else profile i z 0
    (∀ i, Summable (mass i)) →
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let zQ (z : X) (i : Fin (q + q + n)) := ((z i).1, ((z i).2 : Q[Γ]))
    let out (z : X) (i : Fin n) := (zQ z (Fin.natAdd (q + q) i)).2
    let coeff (z : X) := ∏ i, U i (fun j => (z ((a.words i).get j)).1)
      (fun j => (z ((a.words i).get j)).2)
    let C (z : X) := jetKernelOneStepCovariance J (fun i => zQ z (Fin.castAdd n i))
    let C₀ (z : X) := jetKernelOneStepCovariance G (fun i => z (Fin.castAdd n i))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let row (z : X) := (4 / 5 : ℝ) ^ (q + q + n) *
      finiteVolumeJetBBFPositionWeight Γ κ s (out z) *
        ‖coeff z * (contractionCovarianceProduct (C₀ z) h.2.val * (I (C z) - I (C₀ z)))‖
    Summable row ∧
      (s ^ 2) ^ r * (∑' z, row z) ≤
        (max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))) *
          (∏ i, ∑' z, mass i z) *
          ((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
            (s ^ 2) ^ (pins.card - 1)) := by
  classical
  obtain ⟨K, c, hK, hc, hcκ, hPosition⟩ :=
    hmsosSampledShell_principalLiftPositions_le_of_separateLineBudgets κ Lmax b lo hκ hInv hb hb₁ hlo
  refine ⟨K, c, hK, hc, hcκ, ?_⟩
  intro D hD Γ _ P N hN hshape τ hτ k c₁ cΓ cGram point g hmargin hg hwide hcGram hcost hPoint
    hFloor H _ _ A B s J hGram hA hB G hpoint r q n a h pivot pins root hroot m src U hZero hOrd
    R profile hProfile mass hMass X zQ out coeff C C₀ I row
  let T := Fin (r + 1)
  let e := hmsosSampledShell_absoluteOccurrenceEquiv (L := JetLeg) (X := ℤ × ℤ) a pivot
  let c₀ := max (250 * (K * c₁ / cGram)) 2 *
    Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
  let lines := (point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
    (s ^ 2) ^ (pins.card - 1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost₀ : 0 ≤ c₁ := (Classical.choice hg.1.2).line_pos.le
  let W₀ := (s ^ 2) ^ r
  have hW₀ : 0 < W₀ := by dsimp only [W₀]; positivity
  have hRow₀ (z : X) : 0 ≤ row z := by dsimp only [row, finiteVolumeJetBBFPositionWeight]; positivity
  have hP₀ (i : T) (z : R i) (x : ℤ × ℤ) : 0 ≤ profile i z x :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hMass₀ (i : T) (z : R i) : 0 ≤ mass i z := by
    dsimp only [mass]
    split_ifs
    · exact tsum_nonneg (hP₀ i z)
    · exact hP₀ i z 0
  have hc₀ : 0 ≤ c₀ := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _))
    (Real.exp_nonneg _)
  have hLine₀ : 0 ≤ lines := by dsimp only [lines]; positivity
  have hRel (p : (i : T) → R i) :
      Summable (fun x : T → ℤ × ℤ => row (e.symm (p, x))) ∧
      W₀ * (∑' x, row (e.symm (p, x))) ≤ (c₀ * lines) * ∏ i, mass i (p i) := by
    let α (j : Fin (q + q + n)) := ((p (a.owner j)).val (a.wordSlot j)).1
    let y (j : Fin (q + q + n)) := ((p (a.owner j)).val (a.wordSlot j)).2
    let child (i : T) := U i (Prod.fst ∘ (p i).val)
    let ordinary := ∏ i ∈ Finset.univ \ pins, profile i (p i) 0
    let marked (i : pins) := profile i.val (p i.val)
    have hOrd₀ : 0 ≤ ordinary := Finset.prod_nonneg fun i _ => hP₀ i (p i) 0
    have hsigned (i : T) (j : Fin (a.words i).length) :
        α ((a.words i).get j) = ((p i).val j).1 := by
      have he := hmsosSampledShell_absoluteOccurrenceEquiv_symm_apply a pivot p (fun _ => 0)
        ((a.words i).get j)
      have he' := congrArg Prod.fst he
      change _ = α ((a.words i).get j) at he'
      let w (i : T) (u : Fin (a.words i).length) := (((p i).val u).1, ((p i).val u).2 + (0 : ℤ × ℤ))
      have hw : e.symm (p, fun _ => 0) ((a.words i).get j) = w i j := by
        change (jetKernelOneStepWordEquiv a _)
          ((jetKernelOneStepWordEquiv a _).symm w) i j = _
        rw [Equiv.apply_symm_apply]
      have hf := congrArg (fun v : JetLeg × (ℤ × ℤ) => v.1) hw
      exact he'.symm.trans hf
    have hProfileEq (x : T → ℤ × ℤ) :
        ‖(1 : ℂ) * ∏ i, (if i ∈ pins then child i else child i)
          (fun j => x (a.owner ((a.words i).get j)) + y ((a.words i).get j))‖ *
          (∏ i, jetPositionWeight (κ + c) s (Fin.append (src i)
            (fun j => x (a.owner ((a.words i).get j)) + y ((a.words i).get j)))) =
          ordinary * ∏ i : pins, marked i (x i.val) := by
      have hEq := hmsosSampledShell_windingEndpoint_eq_childProfiles a pivot pins m (κ + c) s
        src U hZero hOrd p x
      have hRead (j : Fin (q + q + n)) : (hmsosSampledShell_absoluteOccurrenceEquiv a pivot).symm (p, x) j =
          (α j, x (a.owner j) + y j) :=
        (hmsosSampledShell_absoluteOccurrenceEquiv_symm_apply a pivot p x j).trans
          (Prod.ext rfl (add_comm (y j) (x (a.owner j))))
      simp only [ite_self, one_mul, Function.comp_def, hRead, hsigned, child] at hEq ⊢
      exact hEq
    have hh := hPosition D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram point g hmargin hg hwide
      hcGram hcost hPoint hFloor A B hGram hA hB hpoint a h pins root hroot α y m src child child
      1 ordinary hOrd₀ marked (fun i t => hP₀ i.val (p i.val) t)
      (fun i => hProfile i (p i.val)) (fun x => (hProfileEq x).le)
    have hRead (x : T → ℤ × ℤ) (j : Fin (q + q + n)) : (hmsosSampledShell_absoluteOccurrenceEquiv a pivot).symm (p, x) j =
        (α j, x (a.owner j) + y j) :=
      (hmsosSampledShell_absoluteOccurrenceEquiv_symm_apply a pivot p x j).trans
        (Prod.ext rfl (add_comm (y j) (x (a.owner j))))
    have hprod : ordinary * (∏ i : pins, ∑' x, marked i x) = ∏ i, mass i (p i) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ pins)]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        exact (ite_eq_right (Finset.mem_sdiff.mp hi).2).symm
      · rw [← Finset.prod_coe_sort pins]
        apply Finset.prod_congr rfl
        intro i _
        exact (ite_eq_left i.property).symm
    have hh' :
        Summable (fun x : T → ℤ × ℤ => row (e.symm (p, x))) ∧
        W₀ * (∑' x, row (e.symm (p, x))) ≤ c₀ * ordinary * (∏ i : pins, ∑' x, marked i x) * lines := by
      simpa only [row, coeff, out, zQ, C, C₀, I, e, hRead, hsigned, child, ite_self, one_mul,
        c₀, lines, W₀, s, G, J, Function.comp_def] using hh
    refine ⟨hh'.1, hh'.2.trans_eq ?_⟩
    rw [mul_assoc c₀ ordinary, mul_assoc c₀, hprod]
    ring
  let rowWithUnit (p : X × Unit) := W₀ * row p.1
  have hAbs := hmsosSampledShell_windingOccurrenceMass_le_of_anchorFibre a pivot mass hMass₀ hMass
    (mul_nonneg hc₀ hLine₀) rowWithUnit (fun p => mul_nonneg hW₀.le (hRow₀ p.1)) (by
      intro p
      let he := Equiv.prodUnique (T → ℤ × ℤ) Unit
      have hr := hRel p
      refine ⟨he.summable_iff.mpr (hr.1.mul_left W₀), ?_⟩
      change (∑' u : (T → ℤ × ℤ) × Unit, W₀ * row (e.symm (p, he u))) ≤ _
      rw [he.tsum_eq (fun x => W₀ * row (e.symm (p, x))), tsum_mul_left]
      exact hr.2)
  let he := Equiv.prodUnique X Unit
  change Summable ((fun z : X => W₀ * row z) ∘ he) ∧ _ at hAbs
  rw [he.summable_iff] at hAbs
  have hSum := (summable_mul_left_iff hW₀.ne').mp hAbs.1
  refine ⟨hSum, ?_⟩
  have hTotal := hAbs.2
  change (∑' u : X × Unit, W₀ * row (he u)) ≤ _ at hTotal
  rw [he.tsum_eq (fun x => W₀ * row x), tsum_mul_left] at hTotal
  exact hTotal.trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Sum the nonprincipal image defect at a fixed source allocation
and Wick history. The endpoint is evaluated before adding image
periods, and the output remains the original quotient word
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_longLiftHistoryMass_le_of_childProfiles
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
    {b N κ c : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hshape : ∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u))
    (D : AdaptedInfraredCutoffData) (k : ℕ) (c₁ cΓ cGram point : ℝ) (hcGram : 0 < cGram)
    (hPoint : 0 < point)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    (hwide : SourceRGShellBounds D k (κ + c) c₁ cΓ g)
    (hpoint : ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ g
      (infraredScale D.shell k) cGram c l m q *
        finiteVolumeJetBBFLineWeight Γ κ (infraredScale D.shell k) q ≤ point)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (hpos : ∀ i ∈ pins, 0 < m i) (hzero : ∀ i ∉ pins, m i = 0)
    (hsrc : ∀ v ∈ pins, ∀ (j : Fin (m v)) (l : Fin (m root)),
      ‖rgIntegerDisplacement (src v j - src root l)‖ ≤ b * N / (2 * Real.sqrt 2))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (hGram : ∀ l v, finiteVolumeJetBBFUnitPairing Γ τ g (infraredScale D.shell k)
      (cGram * infraredScale D.shell k) l v = ⟪A l, B v⟫_ℂ)
    (U : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hOrd : ∀ i ∉ pins, ∀ α x t, U i α (fun j => x j + t) = U i α x) :
    let s := infraredScale D.shell k
    let R (i : Fin (r + 1)) :=
      {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
    let profile (i : Fin (r + 1)) (z : R i) :=
      hmsosSampledShell_windingChildProfile (κ + c) s (src i) (U i) z.val
    (∀ (i : pins) z, Summable (profile i.val z)) →
    let mass (i : Fin (r + 1)) (z : R i) :=
      if i ∈ pins then ∑' x, profile i z x else profile i z 0
    (∀ i, Summable (mass i)) →
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let zQ (z : X) (i : Fin (q + q + n)) := ((z i).1, ((z i).2 : Q[Γ]))
    let out (z : X) (i : Fin n) := (zQ z (Fin.natAdd (q + q) i)).2
    let coeff (v : X × Image) := ∏ i, U i (fun j => (v.1 ((a.words i).get j)).1)
      (fun j => (v.1 ((a.words i).get j)).2 - (v.2.val i).val)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    let C (z : X) := jetKernelOneStepCovariance J (fun i => zQ z (Fin.castAdd n i))
    let C₀ (z : X) := jetKernelOneStepCovariance G (fun i => z (Fin.castAdd n i))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let row (v : X × Image) := if ∃ i ∈ pins, v.2.val i ≠ 0 then
      finiteVolumeJetBBFPositionWeight Γ κ s (out v.1) *
        ‖coeff v * (contractionCovarianceProduct (C₀ v.1) h.2.val * I (C v.1))‖ else 0
    Summable row ∧
      (s ^ 2) ^ r * (∑' z, row z) ≤
        Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
          (∏ i, ∑' z, mass i z) *
          ((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
            (s ^ 2) ^ (pins.card - 1)) := by
  classical
  intro s R profile hProfile mass hMass X Image zQ out coeff J G C C₀ I row
  let T := Fin (r + 1)
  let e := hmsosSampledShell_absoluteOccurrenceEquiv (L := JetLeg) (X := ℤ × ℤ) a pivot
  let c₀ := Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2))))
  let lines := (point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
    (s ^ 2) ^ (pins.card - 1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost₀ : 0 ≤ c₁ := (Classical.choice hg.1.2).line_pos.le
  let W₀ := (s ^ 2) ^ r
  have hW₀ : 0 < W₀ := by dsimp only [W₀]; positivity
  have hRow₀ (z : X × Image) : 0 ≤ row z := by
    dsimp only [row, finiteVolumeJetBBFPositionWeight]
    split_ifs <;> positivity
  have hP₀ (i : T) (z : R i) (x : ℤ × ℤ) : 0 ≤ profile i z x :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hMass₀ (i : T) (z : R i) : 0 ≤ mass i z := by
    dsimp only [mass]
    split_ifs
    · exact tsum_nonneg (hP₀ i z)
    · exact hP₀ i z 0
  have hLine₀ : 0 ≤ lines := by dsimp only [lines]; positivity
  let f (v : X × Image) := W₀ * row v
  have hRel (p : (i : T) → R i) :
      Summable (fun v : (T → ℤ × ℤ) × Image => f (e.symm (p, v.1), v.2)) ∧
      (∑' v : (T → ℤ × ℤ) × Image, f (e.symm (p, v.1), v.2)) ≤ (c₀ * lines) * ∏ i, mass i (p i) := by
    let α (j : Fin (q + q + n)) := ((p (a.owner j)).val (a.wordSlot j)).1
    let y (j : Fin (q + q + n)) := ((p (a.owner j)).val (a.wordSlot j)).2
    let child (i : T) := U i (Prod.fst ∘ (p i).val)
    let ordinaryChild (i : T) := if i ∈ pins then (fun _ : Fin (a.words i).length → ℤ × ℤ => (0 : ℂ))
      else child i
    let ordinary := ∏ i ∈ Finset.univ \ pins, profile i (p i) 0
    let marked (i : pins) := profile i.val (p i.val)
    have hOrd₀ : 0 ≤ ordinary := Finset.prod_nonneg fun i _ => hP₀ i (p i) 0
    have hTrans (i : T) (x : Fin (a.words i).length → ℤ × ℤ) (t : ℤ × ℤ) :
        ordinaryChild i (fun j => x j + t) = ordinaryChild i x := by
      by_cases hi : i ∈ pins
      · simp only [ordinaryChild, ite_eq_left hi]
      · simpa only [ordinaryChild, ite_eq_right hi, child] using hOrd i hi _ x t
    have hChild (i : T) : (if i ∈ pins then child i else ordinaryChild i) = child i := by
      by_cases hi : i ∈ pins <;> simp only [ordinaryChild, hi, ite_true, ite_false]
    have hRead (x : T → ℤ × ℤ) (j : Fin (q + q + n)) :
        (hmsosSampledShell_absoluteOccurrenceEquiv a pivot).symm (p, x) j =
          (α j, y j + x (a.owner j)) := hmsosSampledShell_absoluteOccurrenceEquiv_symm_apply a pivot p x j
    have hsigned (i : T) (j : Fin (a.words i).length) :
        α ((a.words i).get j) = ((p i).val j).1 := by
      let w (i : T) (u : Fin (a.words i).length) := (((p i).val u).1, ((p i).val u).2 + (0 : ℤ × ℤ))
      have hw : e.symm (p, fun _ => 0) ((a.words i).get j) = w i j := by
        change (jetKernelOneStepWordEquiv a _)
          ((jetKernelOneStepWordEquiv a _).symm w) i j = _
        rw [Equiv.apply_symm_apply]
      have hf := congrArg (fun v : JetLeg × (ℤ × ℤ) => v.1)
        ((hRead (fun _ => 0) _).symm.trans hw)
      exact hf
    have hProfiles (x : T → ℤ × ℤ) :
        ‖(1 : ℂ) * ∏ i, (if i ∈ pins then child i else ordinaryChild i)
          (fun j => y ((a.words i).get j) + x (a.owner ((a.words i).get j)))‖ *
          (∏ i, jetPositionWeight (κ + c) s (Fin.append (src i)
            (fun j => y ((a.words i).get j) + x (a.owner ((a.words i).get j))))) =
          ordinary * ∏ i : pins, marked i (x i.val) := by
      have hEq := hmsosSampledShell_windingEndpoint_eq_childProfiles a pivot pins m (κ + c) s src U
        hzero (fun i hi a x t => congrArg norm (hOrd i hi a x t)) p x
      simp only [hChild, one_mul]
      simpa only [Function.comp_def, hRead, hsigned, child] using hEq
    let base (v : HmsosSampledShellPinnedAnchors Γ pins) (i : T) :=
      if hi : i ∈ pins then v.1 ⟨i, hi⟩ else infraredTorusImageEquiv Γ (v.2.val i, 0)
    have hPinned (v : HmsosSampledShellPinnedAnchors Γ pins) :
        (∏ i : pins, marked i (base v i.val)) = ∏ i : pins, marked i (v.1 i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [base, dite_eq_left i.property]
    have hh := hmsosSampledShell_longLiftPositions_le_of_separateLineBudgets Γ P hb hN hκ hc hshape
      D k c₁ cΓ cGram point hcGram hPoint τ hτ g hg hwide hpoint a h pins root hroot α y m src
      hpos hzero hsrc A B hA hB hGram ordinaryChild child hTrans 1 ordinary hOrd₀ marked
      (fun i t => hP₀ i.val (p i.val) t) (fun i => hProfile i (p i.val))
      (fun v => (hProfiles (base v)).le.trans_eq (congrArg (ordinary * ·) (hPinned v)))
    have hprod : ordinary * (∏ i : pins, ∑' x, marked i x) = ∏ i, mass i (p i) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ pins)]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.mem_sdiff.mp hi).2).symm
      · rw [← Finset.prod_coe_sort pins]
        exact Finset.prod_congr rfl fun i _ => (ite_eq_left i.property).symm
    have hOwner (i : T) (j : Fin (a.words i).length) : a.owner ((a.words i).get j) = i :=
      a.support i _ (List.get_mem _ _)
    have hIf (P : Prop) [Decidable P] (a : ℂ) (w : ℝ) :
        w * ‖(if P then a else 0)‖ = if P then w * ‖a‖ else 0 := by
      by_cases hp : P <;> simp [hp]
    have hh' :
        Summable (fun v : (T → ℤ × ℤ) × Image => row (e.symm (p, v.1), v.2)) ∧
        W₀ * (∑' v : (T → ℤ × ℤ) × Image, row (e.symm (p, v.1), v.2)) ≤
          c₀ * ordinary * (∏ i : pins, ∑' x, marked i x) * lines := by
      simp only [hChild] at hh
      simpa only [row, coeff, out, zQ, J, G, C, C₀, I, e, hRead, hsigned, child, hOwner,
        one_mul, c₀, lines, W₀, s, mul_assoc, QuotientAddGroup.mk_add, Function.comp_def, hIf] using hh
    refine ⟨hh'.1.mul_left W₀, ?_⟩
    dsimp only [f]
    rw [tsum_mul_left]
    refine hh'.2.trans_eq ?_
    rw [mul_assoc c₀ ordinary, mul_assoc c₀, hprod]
    ring
  have hAbs := hmsosSampledShell_windingOccurrenceMass_le_of_anchorFibre a pivot mass hMass₀ hMass
    (mul_nonneg (Real.exp_nonneg _) hLine₀) f (fun v => mul_nonneg hW₀.le (hRow₀ v)) hRel
  refine ⟨(summable_mul_left_iff hW₀.ne').mp hAbs.1, ?_⟩
  have hTotal := hAbs.2
  change (∑' v : X × Image, W₀ * row v) ≤ _ at hTotal
  rw [tsum_mul_left] at hTotal
  exact hTotal.trans_eq (by ring)

end TiltedIsing.Impl.Transfer

end
