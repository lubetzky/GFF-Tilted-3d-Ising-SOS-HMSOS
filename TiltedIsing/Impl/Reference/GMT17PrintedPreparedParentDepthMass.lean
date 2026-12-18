-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount
import Mathlib.Tactic

/-! # Receiving mass of the prepared printed children -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators InnerProductSpace

/-- Fast unary and branching addresses of a root on the common occurrence index. -/
abbrev PrintedFastIx (I : Type) :=
  JetKernelOneStepCanonicalSelfIndex × I ⊕
    ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I))

/-- The prepared inherited roots at receivers `j + 1`. At each step the
fresh vertex is inserted separately. Its all-slow continuation disappears
on next preparation. An already irrelevant inherited carry is normalized
once; the fast output gets the receiving preparation. -/
@[expose] noncomputable def printedPreparedInheritedRoots
    (D : InfraredShellData) (w z : ℕ → ℝ) (seed : KernelRoots chartCellFermi)
    (prepare : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi) :
    ℕ → KernelRoots chartCellFermi
  | 0 => seed
  | j + 1 =>
    let R := printedPreparedInheritedRoots D w z seed prepare j
    let U := R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
    let H := preparedParentCellFiniteHistory (j := j + 1) (fun i => (w i, z i))
    let O := U.contract ((chartTwoStartUnitCandidate D).pair H)
    let ζ : ℂ := 1 + (z (j + 2) : ℂ)
    ⟨R.Ix ⊕ PrintedFastIx U.Ix,
      Sum.elim (fun i => (R.term i).normalize ζ)
        (fun i => prepare (j + 2) ((O.term (.inr i)).normalize ζ)),
      Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩

/-- Match the actual prepared child words and the resulting printed
parent fibres on the common occurrence address family. The shape
projections are independent of the test. The printed tests already sum both physical starts. The
chart low form divides the ordered packet coefficient by the external factorial. -/
@[expose] def PrintedPreparedFibreTransport (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ)
    (R : ℕ → KernelRoots chartCellFermi) : Prop :=
  ∀ j : ℕ,
    let l := j + 1
    let s : ShellHistory l := fun i => (w i, z i)
    let U := (R j).insert (preparedParentPrintedQuarticKernel D l (w l))
    let O := U.contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    ∃ (child : (R j).Ix → ShellTree j) (tree : O.Ix → Unit ⊕ ShellTree l),
      (∀ (d : ℕ) (q : Probe l (2 * (d + 1))) (τ : ShellTree j),
        let past : ShellHistory j := fun i => (w i, z i)
        HasSum
          (fun i : {i : (R j).Ix // child i = τ} =>
            ((R j).term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a j past 0 p).flatMap (prepareWord (z l))) d γ))) ∧
      ∀ (d : ℕ) (q : Probe (l + 1) (2 * (d + 1))) (τ : GN l d),
        let tag : Unit ⊕ ShellTree l :=
          match τ with
          | .inl _ => .inl ()
          | .inr t => .inr t
        HasSum
          (fun i : {i : O.Ix // tree i = tag} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a j s d q τ)

/-- Weighted part of the printed preparation on the common refinement.
The seed uses the actual bare activity. A contracted child gets
the native trim, the negative inherited quartic mark, and the printed
quadratic correction on the same raw address. The transport identifies
the signed families before their norms are taken. -/
structure PrintedPreparedReceivingTransport (D : InfraredShellData)
    (κ b A B η : ℝ) (a : ℝ) (w z : ℕ → ℝ)
    (seed : KernelRoots chartCellFermi)
    (quadratic : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi) : Prop where
  seedMass : (∑' i, wickJoinedNormAt (seed.term i) κ b (infraredScale D 1)) ≤
    ENNReal.ofReal (A * η)
  seedIrrelevant : ∀ i, (seed.term i).IsIrrelevant
  quadraticIrrelevant : ∀ l K, (quadratic l K).IsIrrelevant
  quadraticZeroOfIrrelevant : ∀ l K, K.IsIrrelevant → quadratic l K = JetKernel.zero chartCellFermi
  quadraticBound : ∀ (j : ℕ) (K : JetKernel chartCellFermi),
    let s := infraredScale D j
    let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
    N < ⊤ →
      wickJoinedNormAt (quadratic (j + 1) K) κ b (infraredScale D (j + 1)) ≤ ENNReal.ofReal B * N
  fibre :
    PrintedPreparedFibreTransport D a w z
      (printedPreparedInheritedRoots D w z seed (fun l K =>
        (((chartTwoStartUnitCandidate D).rem l K).add
          (preparedParentInheritedQuarticMark D l K)).add (quadratic l K)))

private theorem joinedBranch_pretrimMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ)
    {r : ℕ} (hr : 2 ≤ r + 1) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤) :
    (∑' z : JetKernelOneStepColorDatum (r + 1),
      (wickJoinedReweight (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, wickJoinedNormAt (K i) κ b s := by
  let shellNormedGroup := P.normedGroup
  let shellInnerSpace := P.innerSpace
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg P.line_pos.le P.gram_pos.le
  let data := fun (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (color : JetKernelOneStepColorFiber d e.val S) =>
      JetKernelOneStepColorDatum.joinedUnitData (jetKernelOneStepDatumOfFiber (by omega) d e.val S color) P hb hκ K hK
        (fun i => (((b ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ))
  have hh := wickJoined_canonical_branching_norm P hb hκ ζ hr hreserve K hK
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / b
  have hn d e S b : 0 ≤ (data d e S b).norm a τ :=
    (data d e S b).norm_nonneg a τ (by dsimp [a]; positivity) (by dsimp [τ]; positivity)
  have hpoint (z : JetKernelOneStepColorDatum (r + 1)) :
      (wickJoinedReweight (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
        ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ) := by
    have hz := JetKernelOneStepColorDatum.normalized_joinedPretrim_le z P hb hκ ζ hζ K hK
    have hc : (fun i => (((b ^ (z.family.words i).length *
        (Real.sqrt s) ^ (z.family.words i).length : ℝ)) : ℂ)) =
        (fun i => (((b ^ (z.degree i + 2) * (Real.sqrt s) ^ (z.degree i + 2) : ℝ)) : ℂ)) := by
      funext i
      rw [z.length]
    rw [hc] at hz
    exact hz
  have henum :
      (∑' z : JetKernelOneStepColorDatum (r + 1),
        ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
          ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ)) =
      ∑' d, ∑ e, ∑ S, ∑ b, ENNReal.ofReal ((data d e S b).norm a τ) := by
    rw [← (jetKernelOneStepCanonicalEquiv (by omega : 0 < r + 1)).symm.tsum_eq]
    change (∑' z : JetKernelOneStepCanonicalIndex (r + 1),
      ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ)) = _
    simp only [JetKernelOneStepCanonicalIndex, ENNReal.tsum_sigma']
    simp only [tsum_fintype]
  have hfinite (d) :
      (∑ e, ∑ S, ∑ b, ENNReal.ofReal ((data d e S b).norm a τ)) =
      ENNReal.ofReal (∑ e, ∑ S, ∑ b, (data d e S b).norm a τ) := by
    symm
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => hn d e S b)))]
    apply Finset.sum_congr rfl
    intro e _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hn d e S b))]
    apply Finset.sum_congr rfl
    intro S _
    exact ENNReal.ofReal_sum_of_nonneg (fun b _ => hn d e S b)
  calc
    _ ≤ ∑' z : JetKernelOneStepColorDatum (r + 1),
        ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
          ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ) := ENNReal.tsum_le_tsum hpoint
    _ = _ := henum
    _ = ENNReal.ofReal (∑' d, ∑ e, ∑ S, ∑ b, (data d e S b).norm a τ) := by
      simp_rw [hfinite]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun d => Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
          Finset.sum_nonneg (fun b _ => hn d e S b)))) hh.1).symm
    _ ≤ ENNReal.ofReal ((4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, (wickJoinedNormAt (K i) κ b s).toReal) := ENNReal.ofReal_le_ofReal hh.2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      apply Finset.prod_congr rfl
      intro i _
      exact ENNReal.ofReal_toReal (ne_of_lt (hK i))

private theorem joinedContract_pretrimMass {p}
    (R : KernelRoots p) (g : JetKernelOneStepPairingData p)
    {κ b s c₁ cΓ x : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hne : ζ ≠ 0) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hinput : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let O := R.contract g
    let A := JetKernelOneStepCanonicalSelfIndex × R.Ix
    let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → R.Ix)
    (∑' i : A ⊕ B, (wickJoinedReweight ((O.term (Sum.inr i)).normalize ζ) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * x +
        2 * (c₁ / cΓ) * x ^ 2) := by
  intro O A B
  let V := R.term
  have hfin i : wickJoinedNormAt (V i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hinput.trans_lt ENNReal.ofReal_lt_top)
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  let lam := c₁ / cΓ
  have hl : 0 ≤ lam := div_nonneg P.line_pos.le P.gram_pos.le
  let S (i : A) := (wickJoinedReweight ((JetKernel.oneStepCanonicalSelf g i.1 (V i.2)).normalize ζ)
    κ s).pretrimNorm κ b s
  let T (i : B) := (wickJoinedReweight (((JetKernel.oneStepColorContraction g (i.1 + 2) i.2.1
    (fun j => V (i.2.2 j))).smul ((Nat.factorial (i.1 + 2) : ℂ)⁻¹)).normalize ζ) κ s).pretrimNorm κ b s
  have hs : (∑' i, S i) ≤ ENNReal.ofReal (L * x) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
    refine (ENNReal.tsum_le_tsum (fun i => wickJoined_canonical_self_pretrim_estimate_of_finite
      P hb hκ ζ hζ hreserve (V i) (hfin i))).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hinput _
  have ht : (∑' i, T i) ≤ ENNReal.ofReal (2 * lam * x ^ 2) := by
    rw [ENNReal.tsum_sigma']
    apply le_trans _ (jetBranchingSeries_le lam x hl hx hsmall)
    apply ENNReal.tsum_le_tsum
    intro r
    let Q := 4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    calc
      _ ≤ ∑' f : Fin (r + 2) → R.Ix, ENNReal.ofReal Q * ∏ i, wickJoinedNormAt (V (f i)) κ b s := by
        apply ENNReal.tsum_le_tsum
        intro f
        simpa only [Q, T, lam, show r + 1 + 1 = r + 2 by omega,
          show r + 2 - 1 = r + 1 by omega] using
          (joinedBranch_pretrimMass P hb hκ ζ
          (r := r + 1) (by omega) hne hreserve (fun i => V (f i)) (fun i => hfin (f i)))
      _ = ENNReal.ofReal Q * (∑' i, wickJoinedNormAt (V i) κ b s) ^ (r + 2) := by
        rw [ENNReal.tsum_mul_left,
          TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod (r + 2) (fun _ => R.Ix)
            (fun _ i => wickJoinedNormAt (V i) κ b s)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
        dsimp only [Q]
        rw [show (1 / 2 : ℝ) ^ (r + 2) = ((2 : ℝ) ^ (r + 2))⁻¹ by rw [one_div, inv_pow]]
        exact mul_le_mul_right (pow_le_pow_left' hinput _) _
  have hsplit :
      (fun i : A ⊕ B => (wickJoinedReweight ((O.term (Sum.inr i)).normalize ζ) κ s).pretrimNorm κ b s) =
        Sum.elim S T := by
    funext i
    cases i <;> rfl
  rw [hsplit, ENNReal.summable.tsum_sum ENNReal.summable,
    ENNReal.ofReal_add (mul_nonneg hL hx) (by positivity : 0 ≤ 2 * lam * x ^ 2)]
  exact add_le_add hs ht

private theorem receivingPreparation_bound
    (D : InfraredShellData) {κ b Ct Cq B : ℝ}
    (hκ : 0 < κ) (hb : 1 ≤ b) (hCt : 0 ≤ Ct) (hCq : 0 ≤ Cq) (hB : 0 ≤ B)
    (htrim : ∀ j, @JetSamplingKernel.Valid chartCellSampler D (j + 1) →
      ∀ K : JetKernel chartCellFermi,
        let s := infraredScale D j
        let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
        N < ⊤ →
          wickJoinedNormAt ((chartTwoStartUnitCandidate D).rem (j + 1) K)
            κ b (infraredScale D (j + 1)) ≤ ENNReal.ofReal Ct * N)
    (hquartic : ∀ l : ℕ, 1 ≤ l → ∀ b : ℝ, 1 ≤ b →
      ∀ {I : Type} (K : I → JetKernel chartCellFermi),
        let s := infraredScale D l
        (∑' i, (K i).normAt κ b s) < ⊤ →
        (∑' i, wickJoinedNormAt (((chartTwoStartUnitCandidate D).rem l (K i)).add
          (preparedParentInheritedQuarticMark D l (K i))) κ b s) ≤
          (∑' i, wickJoinedNormAt ((chartTwoStartUnitCandidate D).rem l (K i)) κ b s) +
            ENNReal.ofReal (Cq * radius l) * (∑' i, (K i).normAt κ b s))
    {Q : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi}
    (hQ : ∀ (j : ℕ) (K : JetKernel chartCellFermi),
      let s := infraredScale D j
      let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
      N < ⊤ →
        wickJoinedNormAt (Q (j + 1) K) κ b (infraredScale D (j + 1)) ≤ ENNReal.ofReal B * N) :
    ∀ (j : ℕ) (K : JetKernel chartCellFermi),
      let s := infraredScale D j
      let t := infraredScale D (j + 1)
      let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
      N < ⊤ →
        wickJoinedNormAt ((((chartTwoStartUnitCandidate D).rem (j + 1) K).add
          (preparedParentInheritedQuarticMark D (j + 1) K)).add (Q (j + 1) K))
          κ b t ≤ ENNReal.ofReal (Ct + Cq + B) * N := by
  let D' := chartTwoStartUnitCandidate D
  intro j K s t N hN
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : 0 ≤ t := (div_pos D.dStar.property (by positivity)).le
  have hin : K.normAt κ b t ≤ N := by
    refine (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le ht).trans ?_
    rw [show t = s / 2 from infraredScale_succ D j]
    exact wickJoinedNormAt_half_le_reweight_pretrim K κ b s hκ.le hs
  have hr₁ : radius (j + 1) ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hcoeff (J : ℝ) (hJ : 0 ≤ J) : ENNReal.ofReal (J * radius (j + 1)) ≤
      ENNReal.ofReal J := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hJ hr₁)
  have htrim' := htrim j (chartCellSampler_valid D (j + 1)) K hN
  have hq := hquartic (j + 1) (Nat.succ_pos j) b hb
    (fun _ : Unit => K) (by simpa only [tsum_fintype, Fintype.sum_unique] using hin.trans_lt hN)
  simp only [tsum_fintype, Fintype.sum_unique] at hq
  have hq' := hQ j K hN
  have hfirst : wickJoinedNormAt ((D'.rem (j + 1) K).add
      (preparedParentInheritedQuarticMark D (j + 1) K)) κ b t ≤
      (ENNReal.ofReal Ct + ENNReal.ofReal Cq) * N := by
    rw [add_mul]
    exact hq.trans (add_le_add htrim'
      (mul_le_mul' (hcoeff _ hCq) hin))
  refine (wickJoinedNormAt_add_le _ _ κ b t).trans ((add_le_add hfirst hq').trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add hCt hCq,
    ← ENNReal.ofReal_add (add_nonneg hCt hCq) hB]

private theorem printedFresh_joinedMass
    (D : InfraredShellData) {κ b Cf η : ℝ} {w : ℕ → ℝ}
    (hCf : 0 ≤ Cf) (hb : 0 < b) (_hη : 0 ≤ η)
    (hfresh : ∀ l, 1 ≤ l →
      (preparedParentPrintedQuarticKernel D l (w l)).normAt κ b (infraredScale D l) ≤
        ENNReal.ofReal ((1 / 2 + Cf * radius l) * b ^ 4 * ‖(w l : ℂ)‖))
    (hw : ∀ l, |w l| ≤ η) :
    ∀ l, 1 ≤ l →
      wickJoinedNormAt (preparedParentPrintedQuarticKernel D l (w l)) κ b (infraredScale D l) ≤
        ENNReal.ofReal (((1 / 2 + Cf) * b ^ 4) * η) := by
  intro l hl
  have hs : 0 ≤ infraredScale D l := (div_pos D.dStar.property (by positivity)).le
  have hr : radius l ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hK := hfresh l hl
  apply (wickJoinedNormAt_le_normAt_of_degree_le_four _ _ _ _ hs ?_).trans
  · refine hK.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul _ (hw l) (abs_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb.le 4)
    exact add_le_add le_rfl (mul_le_of_le_one_right hCf hr)
  · intro n hn a' x
    rw [preparedParentPrintedQuarticKernel]
    change (jetLocalQuartic _ _).value n a' x + (preparedParentCarryKernel _ _).value n a' x = 0
    have hz : (preparedParentCarryKernel (chartCellSamplingRadius D l) (w l)).value n a' x = 0 := by
      apply JetKernel.ofRelative_support_pred _ _ (fun {n} _ => n ≤ 4) (by intros; rfl) ?_
        n a' x (by omega)
      intro m α y hm
      match m with
      | 0 | 1 | 2 | m + 4 => rfl
      | 3 => exact (hm (by omega)).elim
    rw [hz, add_zero]
    simp [jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]

private theorem preparedReceiving_induction
    (D : InfraredShellData) {κ b c₁ cΓ c T A M F L η : ℝ}
    {w z : ℕ → ℝ} {seed : KernelRoots chartCellFermi}
    {Q : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hTpos : 0 < T) (hM : 0 ≤ M) (hF : 0 ≤ F) (hL : 0 ≤ L) (hη : 0 ≤ η) (hAM : A ≤ M)
    (hc : c = (2 : ℝ) ^ (-(15 / 16 : ℝ)))
    (hLdef : L = T * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2))
    (hsmall : (c₁ / cΓ) * ((M + F) * η) ≤ 1)
    (hclose : c * (M * η) + T * ((L / T) * ((M + F) * η) +
        2 * (c₁ / cΓ) * ((M + F) * η) ^ 2) ≤ M * η)
    (hreserve : ∀ l : ℕ, 1 / Real.sqrt (2 * ‖(1 : ℂ) + (z l : ℂ)‖) +
      4 * (Real.sqrt cΓ / b) ≤ 1)
    (hz : ∀ l, |z l| ≤ 1 / 96)
    (hline : ∀ j : ℕ,
      let s : ShellHistory (j + 1) := fun i => (w i, z i)
      Nonempty (JetKernelTreeShellControl
        ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
        (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) c₁ cΓ))
    (hseed : (∑' i, wickJoinedNormAt (seed.term i) κ b (infraredScale D 1)) ≤
      ENNReal.ofReal (A * η))
    (hseedI : ∀ i, (seed.term i).IsIrrelevant)
    (hQI : ∀ l K, (Q l K).IsIrrelevant)
    (hprep : ∀ (j : ℕ) (K : JetKernel chartCellFermi),
      let s := infraredScale D j
      let t := infraredScale D (j + 1)
      let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
      N < ⊤ →
        wickJoinedNormAt ((((chartTwoStartUnitCandidate D).rem (j + 1) K).add
          (preparedParentInheritedQuarticMark D (j + 1) K)).add (Q (j + 1) K))
          κ b t ≤ ENNReal.ofReal T * N)
    (hFresh : ∀ l, 1 ≤ l →
      wickJoinedNormAt (preparedParentPrintedQuarticKernel D l (w l)) κ b (infraredScale D l)
        ≤ ENNReal.ofReal (F * η)) :
    let R := printedPreparedInheritedRoots D w z seed (fun l K =>
      (((chartTwoStartUnitCandidate D).rem l K).add (preparedParentInheritedQuarticMark D l K)).add
        (Q l K))
    ∀ j : ℕ,
      let l := j + 1
      let P := (R j).insert (preparedParentPrintedQuarticKernel D l (w l))
      (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
        ENNReal.ofReal ((M + F) * η) ∧
      (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤ ENNReal.ofReal ((M + F) * η) := by
  intro R
  let D' := chartTwoStartUnitCandidate D
  let C := M + F
  let lam := c₁ / cΓ
  have hC : 0 ≤ C := add_nonneg hM hF
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hcΓ.le
  have hc₀ : 0 ≤ c := by rw [hc]; positivity
  have hI (j : ℕ) (i : (R j).Ix) : ((R j).term i).IsIrrelevant := by
    induction j with
    | zero => exact hseedI i
    | succ j ih =>
      change ((Sum.elim _ _ : (R j).Ix ⊕ PrintedFastIx _ → JetKernel chartCellFermi) i).IsIrrelevant
      cases i with
      | inl i => exact (ih i).normalize _
      | inr i =>
        exact ((D'.rem_isIrrelevant _ _).add
          (@JetKernel.trim_isIrrelevant chartCellSampler _ _ D _)).add (hQI _ _)
  have hmass (j : ℕ) :
      (∑' i, wickJoinedNormAt ((R j).term i) κ b (infraredScale D (j + 1))) ≤
        ENNReal.ofReal (M * η) := by
    induction j with
    | zero =>
      exact hseed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAM hη))
    | succ j ih =>
      let s := infraredScale D (j + 1)
      let t := infraredScale D (j + 2)
      let U := (R j).insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
      let H := preparedParentCellFiniteHistory (j := j + 1) (fun i => (w i, z i))
      let g := D'.pair H
      let O := U.contract g
      let ζ : ℂ := 1 + (z (j + 2) : ℂ)
      have hs : 0 < s := div_pos D.dStar.property (by positivity)
      have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
        dsimp only [ζ]
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
        exact hz _
      have hne : ζ ≠ 0 := by
        intro hz
        rw [hz] at hζ
        norm_num at hζ
      have hU : (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal (C * η) := by
        change (∑' i : Unit ⊕ (R j).Ix, _) ≤ _
        rw [ENNReal.summable.tsum_sum ENNReal.summable]
        simp only [U, KernelRoots.insert, Sum.elim_inl, Sum.elim_inr, tsum_fintype,
          Fintype.sum_unique]
        refine (add_le_add (hFresh _ (Nat.succ_pos _)) ih).trans_eq ?_
        rw [← ENNReal.ofReal_add (mul_nonneg hF hη) (mul_nonneg hM hη)]
        congr 1
        dsimp only [C]
        ring
      obtain ⟨S⟩ := hline j
      have hraw := joinedContract_pretrimMass U g S hκ hb ζ hne hζ (hreserve (j + 2))
        (mul_nonneg hC hη) hU hsmall
      let N (i : PrintedFastIx U.Ix) :=
        (wickJoinedReweight ((O.term (.inr i)).normalize ζ) κ s).pretrimNorm κ b s
      have hN : (∑' i, N i) ≤ ENNReal.ofReal ((L / T) * (C * η) + 2 * lam * (C * η) ^ 2) := by
        have he : L / T = 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 := by
          rw [hLdef]
          exact mul_div_cancel_left₀ _ hTpos.ne'
        rw [he]
        exact hraw
      have hcarry :
          (∑' i, wickJoinedNormAt (((R j).term i).normalize ζ) κ b t) ≤ ENNReal.ofReal (c * (M * η)) := by
        have hpoint (i : (R j).Ix) := wickJoinedNormAt_irrelevant_carry_bound (hI j i)
          ζ hζ κ b s hκ hb.le hs
        simp only [← hc] at hpoint
        have hts : t = s / 2 := infraredScale_succ D (j + 1)
        rw [hts, ENNReal.ofReal_mul hc₀]
        refine (ENNReal.tsum_le_tsum hpoint).trans ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right ih _
      have hfast :
          (∑' i : PrintedFastIx U.Ix, wickJoinedNormAt
            (((D'.rem (j + 2) ((O.term (.inr i)).normalize ζ)).add
                (preparedParentInheritedQuarticMark D (j + 2) ((O.term (.inr i)).normalize ζ))).add
                (Q (j + 2) ((O.term (.inr i)).normalize ζ))) κ b t) ≤
            ENNReal.ofReal (T * ((L / T) * (C * η) + 2 * lam * (C * η) ^ 2)) := by
        have hfin (i : PrintedFastIx U.Ix) : N i < ⊤ :=
          (ENNReal.le_tsum i).trans_lt (hN.trans_lt ENNReal.ofReal_lt_top)
        rw [ENNReal.ofReal_mul hTpos.le]
        refine (ENNReal.tsum_le_tsum (fun i => hprep (j + 1) _ (hfin i))).trans ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hN _
      change (∑' i : (R j).Ix ⊕ PrintedFastIx U.Ix, _) ≤ _
      rw [ENNReal.summable.tsum_sum ENNReal.summable]
      refine (add_le_add hcarry hfast).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hclose
  intro j l P
  have hP : (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
      ENNReal.ofReal (C * η) := by
    change (∑' i : Unit ⊕ (R j).Ix, _) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [P, KernelRoots.insert, Sum.elim_inl, Sum.elim_inr, tsum_fintype,
      Fintype.sum_unique]
    refine (add_le_add (hFresh _ (Nat.succ_pos _)) (hmass j)).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hF hη) (mul_nonneg hM hη)]
    congr 1
    dsimp only [C]
    ring
  refine ⟨hP, (ENNReal.tsum_le_tsum (fun i => wickNormAt_le_joinedNormAt _ _ _ _ hκ ?_)).trans hP⟩
  exact (div_pos D.dStar.property (by positivity)).le

/-- Choose a degree reserve and smallness using the common receiving
constant, at a fixed admissible spatial rate. -/
private theorem preparedReceivingMass_of_bounds
    (D : InfraredShellData) {κ bMin T Cf c₁ cΓ : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) (hCf : 0 ≤ Cf) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ b : ℝ, 1 ≤ b ∧ bMin ≤ b ∧
    ∀ A : ℝ, 0 ≤ A →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
    ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
    ∀ (w z : ℕ → ℝ), (∀ l, |z l| ≤ 1 / 96) →
    ∀ (seed : KernelRoots chartCellFermi)
      (Q : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi),
      (∑' i, wickJoinedNormAt (seed.term i) κ b (infraredScale D 1)) ≤
        ENNReal.ofReal (A * η) →
      (∀ i, (seed.term i).IsIrrelevant) →
      (∀ l K, (Q l K).IsIrrelevant) →
      (∀ (j : ℕ) (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
        N < ⊤ →
          wickJoinedNormAt ((((chartTwoStartUnitCandidate D).rem (j + 1) K).add
            (preparedParentInheritedQuarticMark D (j + 1) K)).add (Q (j + 1) K))
            κ b (infraredScale D (j + 1)) ≤ ENNReal.ofReal T * N) →
      (∀ l : ℕ, 1 ≤ l →
        wickJoinedNormAt (preparedParentPrintedQuarticKernel D l (w l)) κ b (infraredScale D l)
          ≤ ENNReal.ofReal ((1 / 2 + Cf) * b ^ 4 * η)) →
      (∀ j : ℕ,
        let s : ShellHistory (j + 1) := fun i => (w i, z i)
        Nonempty (JetKernelTreeShellControl
          ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
          (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) c₁ cΓ)) →
      let R := printedPreparedInheritedRoots D w z seed (fun l K =>
        (((chartTwoStartUnitCandidate D).rem l K).add
          (preparedParentInheritedQuarticMark D l K)).add (Q l K))
      ∀ j : ℕ,
        let l := j + 1
        let P := (R j).insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤ ENNReal.ofReal (C * η) := by
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hc_lt : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hS₀ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let v := 1 / Real.sqrt (2 * (1 - (1 / 96 : ℝ)))
  have hv : v < 1 := by
    dsimp only [v]
    rw [div_lt_one (by positivity)]
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  let b := max (max 1 bMin) (max (4 * Real.sqrt cΓ / (1 - v))
    (Real.sqrt (8 * T * jetKernelOneStepSelfConstant * cΓ / (1 - c))))
  have hb : 1 ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let L := T * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hL_half : L ≤ (1 - c) / 2 := by
    have hg : 0 < 1 - c := sub_pos.mpr hc_lt
    have hb' : Real.sqrt (8 * T * jetKernelOneStepSelfConstant * cΓ / (1 - c)) ≤ b :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hnum : 0 ≤ 8 * T * jetKernelOneStepSelfConstant * cΓ / (1 - c) := by positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' 2
    rw [Real.sq_sqrt hnum, div_le_iff₀ hg] at hsq
    have he : L = (4 * T * jetKernelOneStepSelfConstant * cΓ) / b ^ 2 := by
      dsimp only [L]
      rw [div_pow, Real.sq_sqrt hcΓ.le]
      ring
    rw [he, div_le_iff₀ (sq_pos_of_pos hb₀)]
    linarith only [hsq]
  let θ := c + L
  have hθ : θ < 1 := by dsimp only [θ]; linarith
  have hθ₀ : 0 ≤ θ := add_nonneg hc hL
  refine ⟨b, hb, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro A hA
  let F := (1 / 2 + Cf) * b ^ 4
  let M := A + (L * F + 1) / (1 - θ)
  let C := M + F
  let lam := c₁ / cΓ
  let E := T * (2 * lam)
  let J := 1 + lam * C + E * C ^ 2
  let ε := min (1 / 96) J⁻¹
  have hF : 0 < F := by dsimp only [F]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC : 0 < C := add_pos_of_nonneg_of_pos hM hF
  have hlam : 0 < lam := div_pos hc₁ hcΓ
  have hE : 0 < E := by dsimp only [E]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hε : 0 < ε := lt_min (by norm_num) (inv_pos.mpr hJ)
  have hε₉₆ : ε ≤ 1 / 96 := min_le_left _ _
  refine ⟨C, ε, hC, hε, hε₉₆, ?_⟩
  intro η hη hsη w z hz seed Q hseed hseedI hQI hprep hFresh hline R
  have hηJ : η * J ≤ 1 := by
    apply (le_div_iff₀ hJ).mp
    rw [one_div]
    exact hsη.trans (min_le_right _ _)
  have hsmall : lam * (C * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show lam * C ≤ J by dsimp only [J]; linarith only [hE.le, sq_nonneg C, mul_nonneg hE.le (sq_nonneg C)]) hη
    nlinarith only [h, hηJ]
  have hquad : (E * C ^ 2) * η ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show E * C ^ 2 ≤ J by dsimp only [J]; linarith only [mul_nonneg hlam.le hC.le]) hη
    nlinarith only [h, hηJ]
  have hclose : c * (M * η) + T * ((L / T) * (C * η) + 2 * lam * (C * η) ^ 2) ≤ M * η := by
    have hMform : (1 - θ) * M = (1 - θ) * A + (L * F + 1) := by
      dsimp only [M]
      field_simp [ne_of_gt (sub_pos.mpr hθ)]
    have hMle : θ * M + L * F + 1 ≤ M := by
      linarith only [hMform, mul_nonneg (sub_nonneg.mpr hθ.le) hA]
    have hquad' := mul_le_mul_of_nonneg_right hquad hη
    have hlinear := mul_le_mul_of_nonneg_right hMle hη
    calc
      _ = (θ * M + L * F) * η + ((E * C ^ 2) * η) * η := by
        dsimp only [θ, E, C]
        field_simp [hT.ne']
        ring
      _ ≤ _ := by linarith only [hquad', hlinear]
  have hreserve (l : ℕ) :
      1 / Real.sqrt (2 * ‖(1 : ℂ) + (z l : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hh' : ‖(z l : ℂ)‖ ≤ 1 / 96 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hz l
    have hn : 1 - (1 / 96 : ℝ) ≤ ‖(1 : ℂ) + (z l : ℂ)‖ := by
      have he := norm_add_le ((1 : ℂ) + (z l : ℂ)) (-(z l : ℂ))
      rw [add_neg_cancel_right, norm_one, norm_neg] at he
      linarith
    have hroot : 1 / Real.sqrt (2 * ‖(1 : ℂ) + (z l : ℂ)‖) ≤ v :=
      one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
    have hb' : 4 * Real.sqrt cΓ / (1 - v) ≤ b :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hp := (div_le_iff₀ (sub_pos.mpr hv)).mp hb'
    have hlast : 4 * (Real.sqrt cΓ / b) ≤ 1 - v := by
      rw [← mul_div_assoc, div_le_iff₀ hb₀, mul_comm (1 - v)]
      exact hp
    linarith only [hroot, hlast]
  exact preparedReceiving_induction D hκ.le hb₀ hc₁ hcΓ hT hM hF.le hL hη
    (le_add_of_nonneg_right (by positivity) : A ≤ M) (c := c) rfl rfl hsmall hclose hreserve
    hz hline hseed hseedI hQI hprep hFresh

/-- The calibrated inner pairing has the primitive joined-control rate
for every small incoming scalar ratio. -/
private theorem printedPreparedPositiveShellControl (D : InfraredShellData) :
    ∃ c₁ cΓ cap : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ 0 < cap ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap → ∀ (w z : ℕ → ℝ), (∀ l, |z l| ≤ 1 / 96) →
        ∀ j : ℕ,
          let s : ShellHistory (j + 1) := fun i => (w i, z i)
          Nonempty (JetKernelTreeShellControl
            ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
            (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) c₁ cΓ) := by
  obtain ⟨c₁, cΓ, cap, hc₁, hcΓ, hcap, hShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  refine ⟨2 * c₁, 2 * cΓ, cap, by positivity, by positivity, hcap, ?_⟩
  intro κ hκ hκcap w z hz j s
  let D' := chartTwoStartUnitCandidate D
  let H := preparedParentCellFiniteHistory s
  let z₀ := KernelChart.z H
  let ζ := 1 + z₀
  have hz₀ : ‖z₀‖ ≤ 1 / 96 := by
    change ‖(z (j + 1) : ℂ)‖ ≤ 1 / 96
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz (j + 1)
  have hζpos : ζ ≠ 0 := by
    intro hζ
    have he : (1 : ℂ) = ζ + -z₀ := (add_neg_cancel_right _ _).symm
    have hn := norm_add_le ζ (-z₀)
    rw [← he, norm_one, hζ, norm_zero, zero_add, norm_neg] at hn
    linarith
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hn := norm_add_le (1 : ℂ) z₀
    rw [norm_one] at hn
    change ‖1 + z₀‖ ≤ 2
    linarith
  obtain ⟨S⟩ := hShell hκ hκcap (Nat.succ_pos j) H (hz₀.trans (by norm_num))
  have hnew := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  change JetKernelTreeShellControl (rescalePairing (D'.oldUnitPair H) ζ)
    (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (j + 1)) (2 * c₁) (2 * cΓ) at hnew
  rw [D'.rescale_oldUnitPair H hζpos] at hnew
  exact ⟨hnew⟩

/-- The depth induction for the printed prepared receiving family.
The only transport premise is `PrintedPreparedReceivingTransport`.
In particular the coupling threshold and the receiving weights
are chosen before the histories and the depth. -/
theorem printedPreparedReceivingMass_of_transport
    (D : InfraredShellData) (B : ℝ) (hB : 0 ≤ B) :
    ∃ κ b : ℝ, 0 < κ ∧ 1 ≤ b ∧
    ∀ A : ℝ, 0 ≤ A →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
    ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
    ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η → z 0 = 0 →
      (∀ l, |w l| ≤ η ∧ |z l| ≤ η) →
    ∀ (seed : KernelRoots chartCellFermi)
      (quadratic : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi),
      PrintedPreparedReceivingTransport D κ b A B η a w z seed quadratic →
      let R := printedPreparedInheritedRoots D w z seed (fun l K =>
        (((chartTwoStartUnitCandidate D).rem l K).add
          (preparedParentInheritedQuarticMark D l K)).add (quadratic l K))
      PrintedPreparedFibreTransport D a w z R ∧
        ∀ j : ℕ,
          let l := j + 1
          let P := (R j).insert (preparedParentPrintedQuarticKernel D l (w l))
          (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
            ENNReal.ofReal (C * η) ∧
          (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤ ENNReal.ofReal (C * η) := by
  let D' := chartTwoStartUnitCandidate D
  obtain ⟨a₀, ha₀, htrim⟩ := D'.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt rfl
  obtain ⟨a₁, Cq, ha₁, hCq, hquartic⟩ := preparedParentInheritedQuarticRem_joinedMass_of_rawMass
  obtain ⟨Cf, a₂, hCf, ha₂, hfresh⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, a₃, hc₁, hcΓ, ha₃, hShell⟩ := printedPreparedPositiveShellControl D
  let κ := min a₀ (min a₁ (min a₂ a₃))
  have hκ : 0 < κ := lt_min ha₀ (lt_min ha₁ (lt_min ha₂ ha₃))
  have hκ₁ : κ ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₂₃ : κ ≤ min a₂ a₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hκ₂ : κ ≤ a₂ := hκ₂₃.trans (min_le_left _ _)
  have hκ₃ : κ ≤ a₃ := hκ₂₃.trans (min_le_right _ _)
  obtain ⟨Ct, hCt, htrim⟩ := htrim κ hκ (min_le_left _ _)
  have hT : 0 < Ct + Cq + B := by linarith
  obtain ⟨b, hb, _, hmass⟩ := preparedReceivingMass_of_bounds D
    (κ := κ) (bMin := 1) hκ hT hCf.le hc₁ hcΓ
  refine ⟨κ, b, hκ, hb, ?_⟩
  intro A hA
  obtain ⟨C, ε, hC, hε, hε₉₆, hmass⟩ := hmass A hA
  refine ⟨C, ε, hC, hε, hε₉₆, ?_⟩
  intro η hη hsη a w z _ _ hh seed Q hdata R
  have hprep := receivingPreparation_bound D hκ hb hCt.le hCq.le hB
    (htrim b hb) (hquartic hκ.le hκ₁ D) hdata.quadraticBound
  have hFresh := printedFresh_joinedMass D hCf.le (zero_lt_one.trans_le hb) hη
    (fun l hl => hfresh D l hl κ b hκ₂ (w l)) (fun l => (hh l).1)
  exact ⟨hdata.fibre, hmass η hη hsη w z (fun l => (hh l).2.trans (hsη.trans hε₉₆))
    seed Q hdata.seedMass hdata.seedIrrelevant
    hdata.quadraticIrrelevant hprep hFresh
    (hShell κ hκ.le hκ₃ w z (fun l => (hh l).2.trans (hsη.trans hε₉₆)))⟩

end TiltedIsing.Impl.Reference.GMT17Printed
