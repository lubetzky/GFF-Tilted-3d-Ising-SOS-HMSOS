-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedWeight
import Mathlib.Tactic

/-! # Count the common absolute mass of the lifted selected terms -/

public section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The positive lifted integrand uses the individual endpoint
diameters and tree-line lengths, after the spatial reserve has been
distributed. The child inverse areas and parent areas give the
one inverse root area of the weighted chart. -/
@[expose] noncomputable def finiteVolumeBBFLiftedHistoryMass
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (κ s : ℝ) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : ℝ :=
  ‖jetKernelOneStepInputProduct a K z‖ *
    (∏ i, (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2)) *
    (‖contractionCovarianceProduct
      (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j))) h.2.val‖ *
        jetKernelOneStepHistoryLineWeight a κ s h z)

section Counted

attribute [local instance] classicalFinDecidableEq

set_option backward.isDefEq.respectTransparency false in
/-- Count the common positive integrand on the complete pinned
lattice-word carrier. Each parent row is the absolute value of a
single gauged bulk line before any sum over lifts. -/
theorem finiteVolumeBBF_liftedHistoryMass_sum_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (κ s B : ℝ) (hs : 0 < s) (hB : 0 ≤ B)
    (hsum : ∀ l m, Summable (fun z =>
      ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hline : ∀ l m, (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ B / s ^ 2)
    (N : Fin (r + 1) → ℝ) :
    let T (i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
    (∀ i, Summable (T i)) → (∀ i, (∑' y, T i y) ≤ N i) →
    let F := fun z : {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (z ((a.words root).get (pivot root))).2 = 0} =>
      ∑ h, finiteVolumeBBFLiftedHistoryMass a h g K κ s z.val
    Summable F ∧ (∑' z, F z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, N i) * B ^ r) := by
  intro T hTs hTN F
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot
  let P := fun h u => finiteVolumeBBFLiftedHistoryMass a h g K κ s (e.symm u).val
  have hT₀ i y : 0 ≤ T i y := by dsimp [T, jetPositionWeight]; positivity
  let row := fun h y i t => jetKernelOneStepParentRow a g κ s root pivot h y i t
  have hrow h y i t : 0 ≤ row h y i t := by
    dsimp [row, jetKernelOneStepParentRow, jetKernelOneStepLineWeight]
    positivity
  have hrows h y i := jetKernelOneStepParentRow_summable a g hg κ s
    (B / s ^ 2) hsum hline root pivot h y i
  have hrowB h y i : (∑' t, row h y i t) ≤ B := by
    refine (hrows h y i).2.trans_eq ?_
    field_simp
  have hP h u : 0 ≤ P h u := by
    dsimp [P, finiteVolumeBBFLiftedHistoryMass, jetPositionWeight,
      jetKernelOneStepHistoryLineWeight, jetKernelOneStepLineWeight]
    positivity
  have hglue (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
      (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) :
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
        (fun e => e.val.2) h.1.val
      P h (y, x) ≤ 1 * (∏ i, T i (y i)) *
        ∏ i, row h y i
          (x.val i.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected root i)) := by
    dsimp only [P, finiteVolumeBBFLiftedHistoryMass]
    rw [jetKernelOneStep_inputProduct_relative a root pivot K hK]
    have hw (i : Fin (r + 1)) :
        jetPositionWeight κ s (fun j => ((e.symm (y, x)).val ((a.words i).get j)).2) =
          jetPositionWeight κ s (fun j => ((y i).val j).2) := by
      change jetPositionWeight κ s (fun j =>
        (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot).symm
          (y, x)).val ((a.words i).get j)).2) = _
      simp_rw [jetKernelOneStepSpatialEquiv_symm_word]
      simp only [jetPositionWeight, jetPositionDiameter_translate]
    simp_rw [hw]
    have hh := jetKernelOneStep_parent_rows_product a g hg κ s root pivot h y x
    change ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun i => (e.symm (y, x)).val (Fin.castAdd n i))) h.2.val‖ *
      jetKernelOneStepHistoryLineWeight a κ s h (e.symm (y, x)).val = _ at hh
    rw [hh]
    simp only [one_mul, T, row, Finset.prod_mul_distrib]
    apply le_of_eq
    ring_nf
    congr 1
    apply Finset.prod_congr
    · ext v
      simp
    · intro v _
      rfl
  have hh := jetKernelOneStep_counted_spatial_sum a.blackVertex a.whiteVertex root
    T N hT₀ hTs hTN row B 1 hB zero_le_one hrow (fun h y i => (hrows h y i).1)
    hrowB P hP (fun h y x => hglue h y x)
  have he : (fun z => ∑ h, P h z) = F ∘ e.symm := rfl
  rw [he] at hh
  refine ⟨e.symm.summable_iff.mp hh.1, ?_⟩
  rw [← e.symm.tsum_eq F]
  change (∑' z, (F ∘ e.symm) z) ≤ _
  simpa only [one_mul, Nat.add_sub_cancel] using hh.2

end Counted

/-- The product of all child and tree-line measures leaves exactly
one inverse root area in the positive integrand. -/
theorem finiteVolumeBBFLiftedHistoryMass_eq_root_area
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (κ s : ℝ) (hs : 0 < s) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let W := (∏ i, jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2)) *
      ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight κ s
        ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
    finiteVolumeBBFLiftedHistoryMass a h g K κ s z =
      (s ^ 2)⁻¹ * (‖jetKernelOneStepInputProduct a K z‖ *
        ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j))) h.2.val‖ * W) := by
  intro W
  unfold finiteVolumeBBFLiftedHistoryMass jetKernelOneStepHistoryLineWeight
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  dsimp only [W]
  linear_combination
    (‖jetKernelOneStepInputProduct a K z‖ *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j))) h.2.val‖ *
      (∏ i, jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2)) *
      ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight κ s
        ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)) * hc

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The short- and long-lift estimates can be summed under one counted
envelope for the whole selected datum. The sum still contains the
signed difference of the full residual integrals before its modulus. -/
theorem sourceRGShellBounds_liftedDatum_weighted_defect_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
            (Fin (a.words i).length → ℤ × ℤ) → ℂ) (M : Fin (r + 1) → ℝ),
        (∀ i α x t, ‖V i α (fun j => x j + t)‖ = ‖V i α x‖) →
        let T (i : Fin (r + 1))
          (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
          (s ^ 2)⁻¹ * jetPositionWeight (κ + c) s (fun j => (y.val j).2) *
            ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
        (∀ i, Summable (T i)) → (∀ i, (∑' y, T i y) ≤ M i) →
        let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z.val (Fin.castAdd n j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => z.val (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let score := fun (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) =>
          (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
            (fun i => ((z.val (Fin.natAdd (q + q) i)).2 : Q[Γ]))) *
              ‖jetKernelOneStepInputProduct a V z.val *
                (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, score z h) ∧
          (∑' z, ∑ h, score z h) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∏ i, M i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_weighted_selectedLift_defect_le_of_quotientGram D κ b cstar hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot V M hV T hTs hM
    X proj C C₀ I score W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hG (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (m.1, m.2 + t) = G l m := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, add_sub_add_right_eq_sub]
  have hmass := finiteVolumeBBF_liftedHistoryMass_sum_le a root pivot G hG V hV
    (κ + c) s Λ hs hΛ hsum hline M hTs hM
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hscore (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      score z h ≤ W * finiteVolumeBBFLiftedHistoryMass a h G V (κ + c) s z.val := by
    have hh := hres Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
      A B hJ hA hB a h root z.val (jetKernelOneStepInputProduct a V z.val)
    unfold score
    rw [mul_left_comm ((4 / 5 : ℝ) ^ (q + q + n)), mul_assoc (s ^ 2)⁻¹,
      finiteVolumeBBFLiftedHistoryMass_eq_root_area a h G V (κ + c) s hs z.val, mul_left_comm W]
    dsimp only at hh
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))
  have hpos : ∀ z : X, 0 ≤ ∑ h, score z h := fun z =>
    Finset.sum_nonneg (fun h _ => by dsimp [score, finiteVolumeJetBBFPositionWeight]; positivity)
  have hmajor := hmass.1.mul_left W
  have hterm (z : X) : (∑ h, score z h) ≤
      W * ∑ h, finiteVolumeBBFLiftedHistoryMass a h G V (κ + c) s z.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _ => hscore z h)
  have habs := hmajor.of_nonneg_of_le hpos hterm
  refine ⟨habs, (habs.tsum_le_tsum hterm hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hmass.2 hW

end TiltedIsing.Impl.RG
