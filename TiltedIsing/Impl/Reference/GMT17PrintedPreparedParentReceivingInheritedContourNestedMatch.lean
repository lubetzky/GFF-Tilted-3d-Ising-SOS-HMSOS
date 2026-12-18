-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedAnchorRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedPhysical
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedFastLine
import Mathlib.Tactic

/-! # Fixed-valence mixed contour comparison on the actual chart -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem nestedDetWeight_sum_of_directed {j p : ℕ} (D : InfraredShellData)
    (h : Hist j) (L : Position → Position → ℂ)
    (hL : ∀ x y, let g := ((chartTwoStartUnitCandidate D).pair h).value
      (∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector x α * chartConstantSiteVector y β *
        g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y))) =
        if chartSiteParity x = 0 ∧ chartSiteParity y = 1 then L x y else 0)
    (x : Fin (p + p) → Position) :
    (∑ b : Fin (p + p) → Fin 4, printedPreparedNestedDetWeight (p := p) D h b x) =
      printedPreparedDirectedPhysicalDet L (fun i => x (Fin.castAdd p i))
        (fun j => x (Fin.natAdd p j)) := by
  let X (i : Fin p) := x (Fin.castAdd p i)
  let Y (j : Fin p) := x (Fin.natAdd p j)
  let g := ((chartTwoStartUnitCandidate D).pair h).value
  let G (i j : Fin p) (α β : Fin 4) :=
    g (chartZeroJetSite α (chartSiteCell (X i))) (chartZeroJetSite β (chartSiteCell (Y j)))
  let F (i j : Fin p) (α β : Fin 4) :=
    chartConstantSiteVector (X i) α * chartConstantSiteVector (Y j) β * G i j α β
  let E : ((Fin p → Fin 4) × (Fin p → Fin 4)) ≃ (Fin (p + p) → Fin 4) := Fin.appendEquiv p p
  have hterm (b : (Fin p → Fin 4) × (Fin p → Fin 4)) :
      printedPreparedNestedDetWeight (p := p) D h (E b) x =
        (Matrix.of fun i j => F i j (b.1 i) (b.2 j)).det := by
    let U (i : Fin p) := chartConstantSiteVector (X i) (b.1 i)
    let W (j : Fin p) := chartConstantSiteVector (Y j) (b.2 j)
    let A : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j => G i j (b.1 i) (b.2 j)
    have hF : (Matrix.of fun i j => F i j (b.1 i) (b.2 j)) =
        Matrix.of fun i j => U i * (Matrix.of fun i j => W j * A i j) i j := by
      ext i j
      simp only [F, U, W, Matrix.of_apply, A, mul_assoc]
    rw [hF, Matrix.det_mul_column, Matrix.det_mul_row]
    unfold printedPreparedNestedDetWeight
    rw [Fin.prod_univ_add (a := p)]
    have hE : E b = Fin.append b.1 b.2 := rfl
    rw [hE]
    simp only [Fin.append_left, Fin.append_right]
    have hD : (jetKernelOneStepCovariance (q := p) g
        (fun i => chartZeroJetSite (Fin.append b.1 b.2 i) (chartSiteCell (x i)))).det = A.det := by
      congr 1
      ext i j
      simp only [jetKernelOneStepCovariance, Fin.append_left, Fin.append_right, A, G,
        X, Y, Matrix.of_apply]
    rw [hD]
    exact mul_assoc _ _ _
  calc
    _ = ∑ b : (Fin p → Fin 4) × (Fin p → Fin 4),
          (Matrix.of fun i j => F i j (b.1 i) (b.2 j)).det :=
      (Fintype.sum_equiv E _ _ fun b => (hterm b).symm).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, det_sum_fastColors]
      unfold printedPreparedDirectedPhysicalDet
      congr 1
      ext i j
      exact hL (X i) (Y j)

/-- For every pair of positive fast valences, the actual two-shell
chart low form of those unary addresses is the printed fixed-degree
contraction, with the outgoing packet factorial and the incoming
field division made explicit. -/
theorem printedPreparedContour_nestedFast_rawComparison (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) {m d p₀ p₁ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (h₀ : p₀ + p₀ + 2 * (m + 1) = 2 * (e.degree + 1))
    (h₁ : p₁ + p₁ + 2 * (d + 1) = 2 * (m + 1))
    (Q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let M := p₁ + p₁ + N
    let O := printedPreparedTopOutput D a
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let W := contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))
    rescaleEven z m *
      (∑ j : PrintedPreparedUnaryValences (p₀ + p₀ + M - 2) M,
        ∑ i : PrintedPreparedUnaryValences (M - 2) N,
          (JetKernel.oneStepCanonicalSelf g₁ i.val (O.term (.inr (.inl (j.val, e))))).lowForm (2 * d)
            (preparedParentCellProbe D Q)) =
      printedPreparedFibreFactor N *
        ∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe Q γ) (W.symbol d γ) := by
  classical
  intro N M O s g₁ P W
  let n := 2 * (e.degree + 1)
  let B₀ := Fin (p₀ + p₀) → Fin 4
  let B₁ := Fin (p₁ + p₁) → Fin 4
  let hTop : Hist 0 := fun _ => (0, 0)
  let h := preparedParentCellFiniteHistory s
  let g₀ : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair hTop
  let hVal : p₀ + p₀ + M = n := (congrArg (p₀ + p₀ + ·) h₁).trans h₀
  let F := printedPreparedNestedContourRow (p₀ := p₀) (p₁ := p₁) g₀ g₁ D a e Q
  let Y (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin (p₀ + p₀ + M)) :=
    t + e.sites (σ (Fin.cast hVal i))
  let Y₀ (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin (p₀ + p₀)) :=
    Y σ t (Fin.castAdd M i)
  let Y₁ (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin (p₁ + p₁)) :=
    Y σ t (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i))
  let R (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin N) :=
    Y σ t (Fin.natAdd (p₀ + p₀) (Fin.natAdd (p₁ + p₁) i))
  let A (b₀ : B₀) (b₁ : B₁) (σ : Equiv.Perm (Fin n)) (t : Position) :=
    printedPreparedNestedDetWeight (p := p₀) D hTop b₀ (Y₀ σ t) *
      printedPreparedNestedDetWeight (p := p₁) D h b₁ (Y₁ σ t) * printedPreparedMixedPacket Q (R σ t)
  let L₀ (x y : Position) := planeTopPhysicalLine (x - y)
  let L₁ := printedPreparedContourLine 1 z
  let T (σ : Equiv.Perm (Fin n)) (t : Position) :=
    printedPreparedContourTwoFastBlocks h₀ h₁ L₀ L₁ (fun i => e.sites (σ i) + t)
      (printedPreparedMixedPacket Q)
  have hz' : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have ha (b₀ : B₀) (b₁ : B₁) :=
    printedPreparedNestedContourRow_tsum_anchor D a w z hz e hVal Q b₀ b₁
  have hs (b₀ : B₀) (b₁ : B₁) (σ : Equiv.Perm (Fin n)) : Summable (A b₀ b₁ σ) :=
    (ha b₀ b₁).1 σ
  have hTopSum (x : Fin (p₀ + p₀) → Position) :=
    nestedDetWeight_sum_of_directed (p := p₀) D hTop L₀ (printedPreparedBare_topDirectedLine_eq D) x
  have hInnerSum (x : Fin (p₁ + p₁) → Position) :=
    nestedDetWeight_sum_of_directed (p := p₁) D h L₁ (printedPreparedBare_directedFastLine_eq D h z rfl hz') x
  have hPoint (σ : Equiv.Perm (Fin n)) (t : Position) :
      (∑ b₀ : B₀, ∑ b₁ : B₁, A b₀ b₁ σ t) = T σ t := by
    simp only [A, ← Finset.sum_mul, ← Finset.mul_sum]
    change ((∑ b₀ : B₀, printedPreparedNestedDetWeight (p := p₀) D hTop b₀ (Y₀ σ t)) *
      (∑ b₁ : B₁, printedPreparedNestedDetWeight (p := p₁) D h b₁ (Y₁ σ t))) *
        printedPreparedMixedPacket Q (R σ t) = _
    rw [hTopSum (Y₀ σ t), hInnerSum (Y₁ σ t)]
    unfold T printedPreparedContourTwoFastBlocks
    simp only [Y₀, Y₁, R, Y, add_comm t, mul_assoc] <;> rfl
  have hComm (σ : Equiv.Perm (Fin n)) :
      (∑ b₀ : B₀, ∑ b₁ : B₁, ∑' t, A b₀ b₁ σ t) = ∑' t, T σ t := by
    rw [← tsum_congr (hPoint σ),
      Summable.tsum_finsetSum (fun b₀ _ => summable_sum (s := Finset.univ) (fun b₁ _ => hs b₀ b₁ σ))]
    exact Finset.sum_congr rfl fun b₀ _ =>
      (Summable.tsum_finsetSum (fun b₁ _ => hs b₀ b₁ σ)).symm
  have hT (σ : Equiv.Perm (Fin n)) : Summable (T σ) :=
    (summable_sum (s := Finset.univ) (fun b₀ _ =>
      summable_sum (s := Finset.univ) (fun b₁ _ => hs b₀ b₁ σ))).congr (hPoint σ)
  have hChart := printedPreparedContour_nestedFast_lowForm_packed D a w z hz e hp₀ hp₁ hVal Q
  have hColors := printedPreparedNestedContourRow_tsum_colors g₀ g₁ D a e Q hChart.1
  change (∑' v, F v) = _ at hColors
  have hA (b₀ : B₀) (b₁ : B₁) :
      (∑' x : Fin (p₀ + p₀ + M) → Position, F
        (fun i => ((Fin.append b₀ (Fin.append b₁ Q.color) i, JetMultiIndex.zero), x i))) =
        e.activity a * ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, A b₀ b₁ σ t :=
    (ha b₀ b₁).2
  let U (b₀ : B₀) (b₁ : B₁) (σ : Equiv.Perm (Fin n)) :=
    (Equiv.Perm.sign σ : ℂ) * ∑' t, A b₀ b₁ σ t
  have hExpanded : (∑' v, F v) = e.activity a * (∑ b₀, ∑ b₁, ∑ σ, U b₀ b₁ σ) := by
    refine hColors.trans ?_
    change (∑ b₀ : B₀, ∑ b₁ : B₁, ∑' x : Fin (p₀ + p₀ + M) → Position,
      F (fun i => ((Fin.append b₀ (Fin.append b₁ Q.color) i, JetMultiIndex.zero), x i))) = _
    simp only [Finset.mul_sum, U]
    exact Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ =>
      (hA b₀ b₁).trans (Finset.mul_sum _ _ _)
  have hS : (∑ b₀, ∑ b₁, ∑ σ, U b₀ b₁ σ) =
      ∑' t, ∑ σ, (Equiv.Perm.sign σ : ℂ) * T σ t := by
    calc
      _ = ∑ b₀, ∑ σ, ∑ b₁, U b₀ b₁ σ :=
        Finset.sum_congr rfl (fun b₀ _ => Finset.sum_comm)
      _ = ∑ σ, ∑ b₀, ∑ b₁, U b₀ b₁ σ := Finset.sum_comm
      _ = ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, T σ t := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [U, ← Finset.mul_sum, hComm]
      _ = _ := by
        simp_rw [← tsum_mul_left]
        exact (Summable.tsum_finsetSum (fun σ _ => (hT σ).mul_left _)).symm
  rw [hChart.2]
  let c := (pairNormalization p₁ / (p₁.factorial : ℂ)^2) *
    (pairNormalization p₀ / (p₀.factorial : ℂ)^2)
  change rescaleEven z m * (printedPreparedFibreFactor N * c * ∑' v, F v) = _
  rw [hExpanded, hS]
  have hPrinted := (preparedInheritedContour_nestedFast_hasSum_oneOrder D a w z hz' e hp₀ hp₁ h₀ h₁ Q).tsum_eq
  change (∑' t, (rescaleEven z m * e.activity a *
    ((pairNormalization p₀ / (p₀.factorial : ℂ)^2) *
      (pairNormalization p₁ / (p₁.factorial : ℂ)^2))) *
      (∑ σ, (Equiv.Perm.sign σ : ℂ) * T σ t)) = _ at hPrinted
  rw [tsum_mul_left] at hPrinted
  rw [← hPrinted]
  dsimp only [c]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
