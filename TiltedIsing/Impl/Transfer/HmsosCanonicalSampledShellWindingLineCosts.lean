-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalResidual
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTreeImages
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceImageMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellQuotientPins
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellQuotientSourceWeight
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedAnchorBudgets
import Mathlib.Tactic

/-! # Point and integrated line costs for the two winding contributions -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private theorem quotientPinMass_le_of_separateLineBudgets
    {V Q : Type*} [Fintype V] [DecidableEq V] [AddCommGroup Q]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (pins : Finset V) (hpins : pins.Nonempty)
    (head tail : G.edgeSet → V) (hends : ∀ e, e.val = s(head e, tail e))
    (line : G.edgeSet → Q → ℝ) (offset : G.edgeSet → Q)
    {s P I : ℝ} (hs : 0 < s) (hP : 0 < P) (hI : 0 < I)
    (hline : ∀ e d, 0 ≤ line e d) (hpoint : ∀ e d, line e d ≤ P)
    (hsum : ∀ e, Summable (line e))
    (hmass : ∀ e, s ^ 2 * (∑' d, line e d) ≤ I)
    (X : pins → Type*) (proj : (v : pins) → X v → Q)
    (profile : (v : pins) → X v → ℝ) (hprofile₀ : ∀ v x, 0 ≤ profile v x)
    (hprofile : ∀ v, Summable (profile v)) :
    let r := Fintype.card V - 1
    let k := pins.card - 1
    let Anchor := (v : pins) → X v
    let Lift (u : Anchor) := {x : V → Q // ∀ v : pins, x v.val = proj v (u v)}
    let row (a : Σ u, Lift u) :=
      (∏ v, profile v (a.1 v)) *
        ∏ e, line e (a.2.val (head e) - a.2.val (tail e) + offset e)
    Summable row ∧
      (s ^ 2) ^ r * (∑' a, row a) ≤
        (∏ v, ∑' a, profile v a) * ((P ^ k * I ^ (r - k)) * (s ^ 2) ^ k) := by
  intro r k Anchor Lift row
  let t := P / I
  let σ := s * Real.sqrt t
  have ht : 0 < t := div_pos hP hI
  have hσ : 0 < σ := mul_pos hs (Real.sqrt_pos.mpr ht)
  have hArea : σ ^ 2 = s ^ 2 * t := by
    rw [show σ = s * Real.sqrt t from rfl, mul_pow, Real.sq_sqrt ht.le]
  have hCost (e : G.edgeSet) : σ ^ 2 * (∑' d, line e d) ≤ P := by
    rw [hArea, mul_comm (s ^ 2) t, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hmass e) ht.le).trans_eq (div_mul_cancel₀ P hI.ne')
  obtain ⟨hS, hBound⟩ := hmsosSampledShell_quotientPinMass_le G hG pins hpins head tail hends
    line offset hσ hP.le hline hpoint hsum hCost X proj profile hprofile₀ hprofile
  refine ⟨hS, (mul_le_mul_iff_right₀ (pow_pos ht r)).mp ?_⟩
  have hk : k ≤ r := Nat.sub_le_sub_right (Finset.card_le_univ pins) 1
  have hPoint : P = t * I := (div_mul_cancel₀ P hI.ne').symm
  have hPow : I ^ r = I ^ k * I ^ (r - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hArea] at hBound
  calc
    _ = (s ^ 2 * t) ^ r * (∑' a, row a) := by rw [mul_pow]; ring
    _ ≤ (∏ v, ∑' a, profile v a) * (P ^ r * (s ^ 2 * t) ^ k) := hBound
    _ = _ := by
      rw [hPoint, mul_pow t I, hPow, mul_pow (s ^ 2) t, mul_pow t I]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- Sum the normalized residual determinant difference over all absolute
anchors of one Wick history. The endpoint diameter includes all incoming
source positions and pays for the output positions, which may include
retained fermions. The normalized planar line budgets pay the unpinned
vertices, and one area factor remains for every additional marked
child. The exponential covers the short-lift cofactor estimate and
the spatial reserve on long lifts. The integrated cost pays every
unpinned vertex, and the point cost pays each extra pin
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_residualRows_le_of_separateLineBudgets
    (κ Lmax b cstar : ℝ)
    (hκ : 0 < κ) (hInv : 1 ≤ Lmax) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ κ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram point : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g →
          SourceRGShellBounds D k (κ + c) c₁ cΓ g →
          0 < cGram → cΓ ≤ cGram → 0 < point →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l v, J l v = ⟪A l, B v⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ v, ‖B v‖ ≤ 1) →
        let G := fun l v : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
        (∀ l v x, ‖G (l, x) (v, 0)‖ * jetKernelOneStepLineWeight (κ + c) s x ≤ point) →
        ∀ {r q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)), root ∈ pins →
        ∀ (α : Fin (q + q + n) → JetLeg) (y : Fin (q + q + n) → ℤ × ℤ)
          (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ),
        let X := Fin (r + 1) → ℤ × ℤ
        let z (x : X) (j : Fin (q + q + n)) := (α j, x (a.owner j) + y j)
        let child (x : X) (i : Fin (r + 1)) :=
          Fin.append (src i) (fun j => (z x ((a.words i).get j)).2)
        ∀ (output : X → Fin d → ℤ × ℤ),
        (∀ x j, ∃ i v, output x j = child x i v) →
        ∀ (coeff : X → ℂ) (ordinary : ℝ), 0 ≤ ordinary →
        ∀ (profile : pins → (ℤ × ℤ) → ℝ),
        (∀ v x, 0 ≤ profile v x) → (∀ v, Summable (profile v)) →
        (∀ x, ‖coeff x‖ * (∏ i, jetPositionWeight (κ + c) s (child x i)) ≤
          ordinary * ∏ v : pins, profile v (x v.val)) →
        let proj := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
        let C (x : X) := jetKernelOneStepCovariance (fun l v => J (proj l) (proj v))
          (fun j => z x (Fin.castAdd n j))
        let C₀ (x : X) := jetKernelOneStepCovariance G (fun j => z x (Fin.castAdd n j))
        let I (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let ε := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        let row (x : X) := (4 / 5 : ℝ) ^ (q + q + n) * jetPositionWeight κ s (output x) *
          ‖coeff x * (contractionCovarianceProduct (C₀ x) h.2.val * (I (C x) - I (C₀ x)))‖
        Summable row ∧
          (s ^ 2) ^ r * (∑' x, row x) ≤ ε * ordinary *
            (∏ v, ∑' x, profile v x) * (((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
              (s ^ 2) ^ (pins.card - 1))) := by
  classical
  obtain ⟨K, c, hK, hc, hcκ, hres⟩ :=
    hmsosSampledShell_weightedResidual_le_of_quotientGram κ Lmax b cstar hκ hInv hb hb₁ hcstar
  refine ⟨K, c, hK, hc, hcκ, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram point g hmargin hg hwide hcGram hcost
    hPoint hscale H hnorm hinner A B s J hgram hA hB G hpoint r q n d a h pins root hroot
    α y m src X z child output hout coeff ordinary hord profile hprof₀ hprof hcoeff proj C C₀ I ε row
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hε : 0 ≤ ε := by
    dsimp only [ε]
    exact mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  let tree := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e => e.val.2) h.1.val
  let ei := jetKernelOneStepEdgeListEquiv h.1.val
  let bl (j : Fin h.1.val.toList.length) := Fin.castAdd n
    (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))
  let wh (j : Fin h.1.val.toList.length) := Fin.castAdd n
    (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j))
  let u (e : tree.edgeSet) := a.owner (bl (ei.symm e))
  let v (e : tree.edgeSet) := a.owner (wh (ei.symm e))
  have hends (e : tree.edgeSet) : e.val = s(u e, v e) := by
    change e.val = s(a.blackVertex (jetKernelOneStepHistoryBlackEmbedding h.2.val (ei.symm e)),
      a.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding h.2.val (ei.symm e)))
    rw [jetKernelOneStep_history_embedding_endpoints h.1.val.toList a.blackVertex a.whiteVertex
      h.2.val (Finset.mem_filter.mp h.2.property).2]
    exact (congrArg Subtype.val (ei.apply_symm_apply e)).symm
  let L₀ (j : Fin h.1.val.toList.length) (x : ℤ × ℤ) :=
    ‖G (α (bl j), x) (α (wh j), 0)‖ * jetKernelOneStepLineWeight (κ + c) s x
  let L (e : tree.edgeSet) (x : ℤ × ℤ) := L₀ (ei.symm e)
    (x + (y (bl (ei.symm e)) - y (wh (ei.symm e))))
  have hL (e : tree.edgeSet) :
      Summable (L e) ∧ (s ^ 2) * (∑' x, L e x) ≤ c₁ / cGram := by
    let t := Equiv.addRight (y (bl (ei.symm e)) - y (wh (ei.symm e)))
    obtain ⟨hS, hm⟩ := hmsosSampledShell_latticeLine_mass_le D k (κ + c) c₁ cΓ cGram
      hcGram τ hτ g hwide (α (bl (ei.symm e))) (α (wh (ei.symm e)))
    have hS' : Summable (L₀ (ei.symm e)) := by
      simpa only [L₀, G, s, sub_zero] using hS
    have hm' : s ^ 2 * (∑' x, L₀ (ei.symm e) x) ≤ c₁ / cGram := by
      simpa only [L₀, G, s, sub_zero] using hm
    exact ⟨t.summable_iff.mpr hS', (by
      change s ^ 2 * (∑' x, L₀ (ei.symm e) (t x)) ≤ c₁ / cGram
      rw [t.tsum_eq]
      exact hm')⟩
  let major (x : X) := (∏ p : pins, profile p (x p.val)) *
    ∏ e, L e (x (u e) - x (v e))
  have hm : Summable major ∧ (s ^ 2) ^ r * (∑' x, major x) ≤
      (∏ p, ∑' a, profile p a) * (((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
              (s ^ 2) ^ (pins.card - 1))) := by
    simpa only [major, X, Fintype.card_fin, Nat.add_one_sub_one] using
      hmsosSampledShell_sourceAnchorMass_le_of_separateLineBudgets tree (wickSpanningTrees_isTree h.1.property)
        pins ⟨root, hroot⟩ u v hends L hs hPoint (div_pos S.line_pos hcGram)
        (fun e x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (fun e x => hpoint _ _ _) (fun e => (hL e).1) (fun e => (hL e).2)
        profile hprof₀ hprof
  have hrow₀ (x : X) : 0 ≤ row x := by dsimp only [row, jetPositionWeight]; positivity
  have hpoint' (x : X) : row x ≤ (ε * ordinary) * major x := by
    have hr := (hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hmargin hg hcost
      hscale A B hgram hA hB a h root (z x) m src (output x) (coeff x) (hout x)).2
    change row x ≤ ε * (‖coeff x‖ * ‖contractionCovarianceProduct (C₀ x) h.2.val‖ *
      hmsosSampledShell_liftWeight a h (fun j => (z x j).2) m src (κ + c) s) at hr
    let d (j : Fin h.1.val.toList.length) := (z x (bl j)).2 - (z x (wh j)).2
    let lineProd := ∏ e : tree.edgeSet, L e (x (u e) - x (v e))
    have hnonneg : 0 ≤ lineProd :=
      Finset.prod_nonneg fun e _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hlines :
        ‖contractionCovarianceProduct (C₀ x) h.2.val‖ *
          (∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight (κ + c) s (d j)) =
          lineProd := by
      rw [jetKernelOneStep_history_covariance_prod, norm_prod, ← Finset.prod_mul_distrib]
      refine Eq.trans ?_ (Equiv.prod_comp ei (fun e => L e (x (u e) - x (v e))))
      apply Finset.prod_congr rfl
      intro j _
      simp only [L, u, v, ei.symm_apply_apply]
      have he : x (a.owner (bl j)) - x (a.owner (wh j)) + (y (bl j) - y (wh j)) = d j := by
        dsimp only [d, z]
        abel
      rw [he]
      simp only [L₀, C₀, G, jetKernelOneStepCovariance, bl, wh, d, z,
        jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
        jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, sub_zero]
    refine hr.trans ?_
    unfold hmsosSampledShell_liftWeight
    change ε * (‖coeff x‖ * ‖contractionCovarianceProduct (C₀ x) h.2.val‖ *
      ((∏ i, jetPositionWeight (κ + c) s (child x i)) *
        ∏ j, jetKernelOneStepLineWeight (κ + c) s (d j))) ≤ _
    calc
      _ = ε * ((‖coeff x‖ * ∏ i, jetPositionWeight (κ + c) s (child x i)) * lineProd) := by
        rw [← hlines]
        ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcoeff x) hnonneg)
          hε).trans_eq ?_
        dsimp only [major, lineProd]
        ring
  have hS := (hm.1.mul_left (ε * ordinary)).of_nonneg_of_le hrow₀ hpoint'
  refine ⟨hS, (mul_le_mul_of_nonneg_left (hS.tsum_le_tsum hpoint' (hm.1.mul_left _))
    (by positivity)).trans ?_⟩
  rw [tsum_mul_left, mul_left_comm]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hm.2 (mul_nonneg hε hord))

set_option backward.isDefEq.respectTransparency false in
/-- Sum the nonzero source-image defect of an actual Wick history over
all base anchors and relative periods, with the internal coordinates and
ordered source labels fixed. The ordinary anchors range over one quotient
cell, and each marked anchor ranges over the full lattice. Each extra pin uses the point cost and each unpinned vertex uses the
integrated line cost of the normalized shell. Their use
preserves the pinning factor `(s ^ 2) ^ (pins.card - 1)` and the
retained source and field weight in the same estimate as the winding
exponential (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceImageRows_le_of_separateLineBudgets
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
    {b N κ c : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hshape : ∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u))
    (D : AdaptedInfraredCutoffData) (k : ℕ) (c₁ cΓ cGram point : ℝ) (hcGram : 0 < cGram)
    (hPoint : 0 < point)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    (hwide : SourceRGShellBounds D k (κ + c) c₁ cΓ g)
    (hpoint : ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ g
      (infraredScale D.shell k) cGram c l m q *
        finiteVolumeJetBBFLineWeight Γ κ (infraredScale D.shell k) q ≤ point)
    {r q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (α : Fin (q + q + n) → JetLeg) (y : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (hpos : ∀ i ∈ pins, 0 < m i) (hzero : ∀ i ∉ pins, m i = 0)
    (hsrc : ∀ v ∈ pins, ∀ (j : Fin (m v)) (l : Fin (m root)),
      ‖rgIntegerDisplacement (src v j - src root l)‖ ≤ b * N / (2 * Real.sqrt 2))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (hGram : ∀ l v, finiteVolumeJetBBFUnitPairing Γ τ g (infraredScale D.shell k)
      (cGram * infraredScale D.shell k) l v = ⟪A l, B v⟫_ℂ)
    (ordinary : ℝ) (hordinary : 0 ≤ ordinary)
    (profile : pins → (ℤ × ℤ) → ℝ) (hprofile₀ : ∀ v x, 0 ≤ profile v x)
    (hprofile : ∀ v, Summable (profile v)) :
    let s := infraredScale D.shell k
    let Anchor := (v : pins) → ℤ × ℤ
    let Lift (u : Anchor) := {x : Fin (r + 1) → Q[Γ] // ∀ v : pins, x v.val = u v}
    let Pinned := Σ u, Lift u
    let z (p : Pinned) (j : Fin (q + q + n)) : JetLeg × (ℤ × ℤ) :=
      let i := a.owner j
      (α j, y j + if hi : i ∈ pins then p.1 ⟨i, hi⟩ else
        infraredTorusImageEquiv Γ (p.2.val i, 0))
    let child (p : Pinned) (i : Fin (r + 1)) :=
      Fin.append (src i) (fun j => (z p ((a.words i).get j)).2)
    ∀ output : Pinned → Fin d → Q[Γ],
    (∀ p j, ∃ i v, output p j = (child p i v : Q[Γ])) →
    ∀ coeff : Pinned → ℂ,
    (∀ p, ‖coeff p‖ * (∏ i, jetPositionWeight (κ + c) s (child p i)) ≤
        ordinary * ∏ v, profile v (p.1 v)) →
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
    let proj (p : Pinned) (j : Fin (q + q)) : JetLeg × Q[Γ] :=
      ((z p (Fin.castAdd n j)).1, (z p (Fin.castAdd n j)).2)
    let J (p : Pinned) := jetKernelOneStepCovariance
      (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) (proj p)
    let I (p : Pinned) := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex (J p) t h.2.val).det
    let Image := {η : Fin (r + 1) → Γ // η root = 0}
    let C (p : Pinned) (η : Image) := jetKernelOneStepCovariance G
      (fun j => ((z p (Fin.castAdd n j)).1,
        (z p (Fin.castAdd n j)).2 + (η.val (a.owner (Fin.castAdd n j))).val))
    let row (p : Pinned × Image) := if ∃ v ∈ pins, p.2.val v ≠ 0 then
      coeff p.1 * (contractionCovarianceProduct (C p.1 p.2) h.2.val * I p.1) else 0
    let W (p : Pinned) := finiteVolumeJetBBFPositionWeight Γ κ s (output p)
    let mass (p : Pinned × Image) := W p.1 * ‖row p‖
    Summable mass ∧
      (s ^ 2) ^ r * (∑' p, mass p) ≤
        Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
          ordinary * (∏ v, ∑' x, profile v x) * ((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
          (s ^ 2) ^ (pins.card - 1)) := by
  classical
  intro s Anchor Lift Pinned z child output hout coeff hcoeff G proj J I Image C row W mass
  let R := Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2))))
  have hR : 0 ≤ R := (Real.exp_pos _).le
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  let tree := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e => e.val.2) h.1.val
  let ei := jetKernelOneStepEdgeListEquiv h.1.val
  let bl (e : tree.edgeSet) := Fin.castAdd n
    (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val (ei.symm e)))
  let wh (e : tree.edgeSet) := Fin.castAdd n
    (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val (ei.symm e)))
  let depth := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  have hends (e : tree.edgeSet) : e.val = s(a.owner (bl e), a.owner (wh e)) := by
    have hb : a.owner (bl e) = a.blackVertex (jetKernelOneStepHistoryBlackEmbedding h.2.val
        (ei.symm e)) := rfl
    have hw : a.owner (wh e) = a.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding h.2.val
        (ei.symm e)) := rfl
    rw [hb, hw, jetKernelOneStep_history_embedding_endpoints h.1.val.toList
      a.blackVertex a.whiteVertex h.2.val (Finset.mem_filter.mp h.2.property).2]
    have he := congrArg Subtype.val (ei.apply_symm_apply e)
    exact he.symm
  let Lc (e : tree.edgeSet) :=
    hmsosSampledShell_unitImageEnvelope Γ g s cGram c (α (bl e)) (α (wh e))
  let lineWeight := finiteVolumeJetBBFLineWeight Γ κ s
  let L (e : tree.edgeSet) (x : Q[Γ]) := Lc e x * lineWeight x
  let offset (e : tree.edgeSet) : Q[Γ] := ((y (bl e) - y (wh e) : ℤ × ℤ) : Q[Γ])
  obtain ⟨hL₀, hLm⟩ := hmsosSampledShell_unitImageEnvelope_mass_le Γ D k κ c c₁ cΓ cGram
    hκ hcGram g hwide
  have hweight₀ (x : Q[Γ]) : 0 ≤ lineWeight x := (Real.exp_pos _).le
  have hLm' (e : tree.edgeSet) : s ^ 2 * (∑' x, L e x) ≤ c₁ / cGram :=
    hLm (α (bl e)) (α (wh e))
  let disp (p : Pinned) (e : tree.edgeSet) :=
    p.2.val (a.owner (bl e)) - p.2.val (a.owner (wh e)) + offset e
  let major (p : Pinned) := (∏ v, profile v (p.1 v)) *
    ∏ e, L e (disp p e)
  have hm : Summable major ∧ (s ^ 2) ^ r * (∑' p, major p) ≤
      (∏ v, ∑' x, profile v x) * ((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
          (s ^ 2) ^ (pins.card - 1)) := by
    simpa only [major, disp, Pinned, Lift, Anchor, Function.comp_apply, Fintype.card_fin,
      Nat.add_one_sub_one] using
      quotientPinMass_le_of_separateLineBudgets tree (wickSpanningTrees_isTree h.1.property)
        pins ⟨root, hroot⟩ (a.owner ∘ bl) (a.owner ∘ wh) hends L offset hs hPoint (div_pos S.line_pos hcGram)
        (fun e x => mul_nonneg (hL₀ (α (bl e)) (α (wh e)) x) (hweight₀ x))
        (fun e x => hpoint (α (bl e)) (α (wh e)) x)
        (fun _ => (hasSum_fintype _).summable) hLm' (fun _ => ℤ × ℤ)
        (fun _ x => (x : Q[Γ])) profile hprofile₀ hprofile
  have hz (p : Pinned) (j : Fin (q + q + n)) :
      ((z p j).2 : Q[Γ]) = (y j : Q[Γ]) + p.2.val (a.owner j) := by
    simp only [z]
    rw [QuotientAddGroup.mk_add]
    split
    · rename_i hj
      rw [p.2.property ⟨a.owner j, hj⟩]
    · rw [infraredTorusImageEquiv_quotient]
  have hdisp (p : Pinned) (e : tree.edgeSet) :
      (((z p (bl e)).2 - (z p (wh e)).2 : ℤ × ℤ) : Q[Γ]) = disp p e := by
    rw [QuotientAddGroup.mk_sub, hz, hz]
    dsimp only [disp, offset]
    rw [QuotientAddGroup.mk_sub]
    abel
  have hW₀ (p : Pinned) : 0 ≤ W p := (Real.exp_pos _).le
  have hW (p : Pinned) : W p ≤
      (∏ i, jetPositionWeight κ s (child p i)) * ∏ e, lineWeight (disp p e) := by
    let Qchild (i : Fin (r + 1)) := Fin.append (fun j => (src i j : Q[Γ]))
      (fun j => ((z p ((a.words i).get j)).2 : Q[Γ]))
    have hchild (i : Fin (r + 1)) : Qchild i = fun j => (child p i j : Q[Γ]) := by
      funext j
      exact Fin.addCases (fun t => by simp [Qchild, child]) (fun t => by simp [Qchild, child]) j
    have hw := hmsosSampledShell_quotientSourceWeight_le Γ a h root (fun j => ((z p j).2 : Q[Γ]))
      m (fun i j => (src i j : Q[Γ])) (output p) hκ hs.le (fun j => by
        obtain ⟨i, u, hu⟩ := hout p j
        exact ⟨i, u, hu.trans (congrFun (hchild i) u).symm⟩)
    change W p ≤ (∏ i, finiteVolumeJetBBFPositionWeight Γ κ s (Qchild i)) * _ at hw
    have hl : (∏ j : Fin h.1.val.toList.length, lineWeight
        (((z p (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 : Q[Γ]) -
          ((z p (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2 : Q[Γ]))) =
        ∏ e, lineWeight (disp p e) := by
      refine Eq.trans ?_ (Equiv.prod_comp ei (fun e => lineWeight (disp p e)))
      apply Finset.prod_congr rfl
      intro j _
      rw [← hdisp p (ei j), QuotientAddGroup.mk_sub]
      simp only [bl, wh, ei.symm_apply_apply]
    change W p ≤ _ * (∏ j, _) at hw
    rw [hl] at hw
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ => hweight₀ _))
    apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro i _
    rw [hchild i]
    exact hmsosSampledShell_quotientWeight_le_lift Γ (child p i) hκ hs.le
  have hrow (p : Pinned) :
      Summable (fun η => mass (p, η)) ∧
      (∑' η, mass (p, η)) ≤ (R * ordinary) * major p := by
    let A₀ (i : Fin q) := A (proj p (Fin.castAdd q i))
    let B₀ (i : Fin q) := B (proj p (Fin.natAdd q i))
    have hJ : J p = fun i j => ⟪A₀ i, B₀ j⟫_ℂ := by
      ext i j
      exact hGram _ _
    have hI : I p = ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex
          (fun i j => ⟪A₀ i, B₀ j⟫_ℂ) t h.2.val).det := by
      dsimp only [I]
      rw [hJ]
    simp only [mass, row, hI]
    obtain ⟨hr, hbnd⟩ := hmsosSampledShell_sourceImages_mass_le_of_quotientGram Γ P hb hN hc
      hshape D k c₁ cΓ cGram hcGram τ hτ g hg a h pins root hroot (z p) m src
      hpos hzero hsrc A₀ B₀ (fun _ => hA _) (fun _ => hB _) (coeff p)
    refine ⟨hr.mul_left (W p), ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hbnd (hW₀ p)).trans ?_
    let F (e : tree.edgeSet) := Lc e (disp p e)
    let lineProd := ∏ e, F e
    have hlineProd : 0 ≤ lineProd := Finset.prod_nonneg fun e _ =>
      hL₀ (α (bl e)) (α (wh e)) _
    have he : (∏ v : {v : Fin (r + 1) // v ≠ root},
        hmsosSampledShell_unitImageEnvelope Γ g s cGram c
          (z p (jetKernelOneStepParentBlackSlot a h root v)).1
          (z p (jetKernelOneStepParentWhiteSlot a h root v)).1
          (((z p (jetKernelOneStepParentBlackSlot a h root v)).2 -
            (z p (jetKernelOneStepParentWhiteSlot a h root v)).2 : ℤ × ℤ) : Q[Γ])) =
          lineProd := by
      let edge := depth.trans ei
      refine Eq.trans ?_ (Equiv.prod_comp edge F)
      apply Finset.prod_congr rfl
      intro v _
      have heq : ei.symm (edge v) = depth v := ei.symm_apply_apply (depth v)
      simp only [Lc, F, bl, wh, heq, jetKernelOneStepParentBlackSlot,
        jetKernelOneStepParentWhiteSlot, depth]
      change hmsosSampledShell_unitImageEnvelope Γ g s cGram c _ _
        (((z p _).2 - (z p _).2 : ℤ × ℤ) : Q[Γ]) = _
      have eq := hdisp p (edge v)
      simpa only [bl, wh, heq, depth] using congrArg
        (hmsosSampledShell_unitImageEnvelope Γ g s cGram c (α (bl (edge v))) (α (wh (edge v)))) eq
    change W p * (R * ((‖coeff p‖ * ∏ i, jetPositionWeight c s (child p i)) * _)) ≤ _
    rw [he]
    let B (w : ℝ) := ∏ i, jetPositionWeight w s (child p i)
    let J := ∏ e, lineWeight (disp p e)
    let Q := ∏ e, L e (disp p e)
    have hQ : 0 ≤ Q := Finset.prod_nonneg fun e _ =>
      mul_nonneg (hL₀ (α (bl e)) (α (wh e)) _) (hweight₀ _)
    have hB : B κ * B c = B (κ + c) := by
      rw [show B κ * B c = ∏ i, jetPositionWeight κ s (child p i) *
        jetPositionWeight c s (child p i) from Finset.prod_mul_distrib.symm]
      apply Finset.prod_congr rfl
      intro i _
      unfold jetPositionWeight
      rw [← Real.exp_add, ← add_mul]
    have hJ : lineProd * J = Q := Finset.prod_mul_distrib.symm
    change W p * (R * ((‖coeff p‖ * B c) * lineProd)) ≤ _
    calc
      _ ≤ (B κ * J) * (R * ((‖coeff p‖ * B c) * lineProd)) :=
        mul_le_mul_of_nonneg_right (hW p) (mul_nonneg hR (mul_nonneg
          (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
          hlineProd))
      _ = R * (‖coeff p‖ * (B κ * B c) * (lineProd * J)) := by ring
      _ = R * (‖coeff p‖ * B (κ + c) * Q) := by rw [hB, hJ]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcoeff p) hQ) hR).trans_eq
        (by dsimp only [major, Q]; ring)
  have hmass₀ (p : Pinned × Image) : 0 ≤ mass p := mul_nonneg (hW₀ _) (norm_nonneg _)
  have hcols : Summable (fun p => ∑' η, mass (p, η)) :=
    (hm.1.mul_left (R * ordinary)).of_nonneg_of_le
      (fun p => tsum_nonneg fun _ => hmass₀ _) (fun p => (hrow p).2)
  have hsums : Summable mass :=
    (summable_prod_of_nonneg hmass₀).mpr ⟨fun p => (hrow p).1, hcols⟩
  refine ⟨hsums, ?_⟩
  rw [hsums.tsum_prod]
  calc
    _ ≤ (s ^ 2) ^ r * (∑' p, (R * ordinary) * major p) :=
      mul_le_mul_of_nonneg_left
        (hcols.tsum_le_tsum (fun p => (hrow p).2) (hm.1.mul_left _)) (by positivity)
    _ = (R * ordinary) * ((s ^ 2) ^ r * ∑' p, major p) := by rw [tsum_mul_left, mul_left_comm]
    _ ≤ _ := by
      simpa only [R, mul_assoc] using (mul_le_mul_of_nonneg_left hm.2 (mul_nonneg hR hordinary))

end TiltedIsing.Impl.Transfer

end
