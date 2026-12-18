-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlane
public import TiltedIsing.Impl.Reference.C3SeedNoReciprocalAlias
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.MarkedBudgetRouteA
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionConclusion
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedMarkedExpansions
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import TiltedIsing.Impl.RG.JetKernelEndpointWeight
import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport
import Mathlib.Tactic

/-! # Route B for the marked budget: signed difference of two runs 

`p180MarkedBudget_of_f54Runs` is the reduction of the
marked budget to the two prescribed expansions `X`, `Y` (admissibility, difference budget) and the
two calibrations `hY`, `hX`; it is conditional on them. Nothing here constructs `X` or `Y`. -/

@[expose] public section
open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer
open scoped ENNReal NNReal
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
noncomputable section
local notation "Col" => (Fin 2 → Fin 3)
local notation "E" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- Pin slot zero, retaining the ordered displacement first minus second. -/
def p180Item5Pair (U : SourceWord → Raw) (c : Col) (z : Z) : ℂ :=
  U (List.ofFn (![(0, c 0), (-z, c 1)] : Fin 2 → CoefficientRgEdge))
    0 Fin.elim0 Fin.elim0

theorem p180CountCost_le_of_item5 (U : SourceWord → Raw) {κ b s : ℝ}
    (hk : 0 ≤ κ) (hs : 0 < s) :
    p180CountCost (κ/2) s (fun _ : Unit => p180Item5Pair U) ≤
      jointSectorMass U κ b s 0 1 := by
  classical
  let e : Col × (Unit × Z) → Item5PinnedSources 1 0 := fun p =>
    ⟨![(0, p.1 0), (-p.2.2, p.1 1)], by simp [item5_anchor_eq]⟩
  have he : Function.Injective e := by
    rintro ⟨c, _, x⟩ ⟨d, _, y⟩ h
    have h₀ := congrFun (congrArg Subtype.val h) 0
    have h₁ := congrFun (congrArg Subtype.val h) 1
    simp [e] at h₀ h₁
    exact Prod.ext (by funext i; fin_cases i; exact h₀; exact h₁.2)
      (Prod.ext (Subsingleton.elim _ _) h₁.1)
  unfold jointSectorMass
  refine le_trans ?_ (le_iSup _ (0 : Z))
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective he _)
  unfold p180CountCost
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun c _ => ENNReal.tsum_le_tsum fun p => ?_
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → JetLeg))
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → Z))
  let v := (e (c,p)).val
  let w := Fin.append (Fin.elim0 : Fin 0 → Z) (anchor ∘ v)
  have he₀ : w (Fin.natAdd 0 (0 : Fin 2)) = 0 := by
    simp only [w, Fin.append_right, Function.comp_apply]
    simp [v, e, item5_anchor_eq]
  have he₁ : w (Fin.natAdd 0 (1 : Fin 2)) = (-p.2.1, p.2.2) := by
    simp only [w, Fin.append_right, Function.comp_apply]
    simp [v, e, item5_anchor_eq]
  have hd := jetSourceEdgeLength_le_treeLength (by decide) s hs.le w
    (Fin.natAdd 0 (0 : Fin 2)) (Fin.natAdd 0 (1 : Fin 2))
  rw [he₀, he₁] at hd
  have hd' : Real.sqrt (s * ‖packet9ScalarLatticePosition p.2‖) ≤
      2 * conditionalRGPositionTreeLength s w := by
    rw [← referencePairCoordinates_norm, show referencePairCoordinates
      (packet9ScalarLatticePosition p.2) = ((p.2.1 : ℝ), (p.2.2 : ℝ)) from rfl]
    simpa [conditionalRGScaledEdgeLength, momentumNorm] using hd
  have hw : packet8ConnectingWeight (κ/2) s (packet9ScalarLatticePosition p.2) ≤
      Real.exp (κ * conditionalRGPositionTreeLength s w) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd' hk]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  have hdim : engineeringDimension 0 (1+1) = 0 := by norm_num [engineeringDimension]
  simp only [hdim, neg_zero, Real.rpow_zero, jetWordOrder, Finset.sum_of_isEmpty,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

/-- Both prescribed runs use one sampler. Constants precede the runs. -/
theorem p180Item5Cost_of_f54 (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs) :
    ∃ a k b ε C : ℝ, 0 < a ∧ 0 < k ∧ k ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε ∧ 0 < C ∧
    ∀ (X Y : Item5PrescribedExpansion D) (δ K : ℝ), 0 ≤ δ → δ ≤ ε → 0 ≤ K →
      ∀ j : ℕ, X.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        Y.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
        X.DifferenceBudget Y k b ρ c₁ cΓ 1 0 K (fun t => K * decay (1/32)^t) j →
        p180CountCost a (infraredScale A.shell j) (fun _ : Unit =>
          p180Item5Pair (item5Difference (Y.connectedOutput j) (X.connectedOutput j))) ≤
          ENNReal.ofReal (C * K * (decay (1/4)^j +
            ∑ t ∈ Finset.range (j+1), decay (1/4)^(j-t) * decay (1/32)^t)) := by
  obtain ⟨κ, k, d, b, ε, η, τ, hp, hsk, hk, _, _, hd, hdb, _, hε, _, hη, H⟩ :=
    D.item5_f54 A hS hD c₁ cΓ 1 κ₀ (1/192) ρ Cend Cz Cs
      h₁ hΓ le_rfl hκ (by norm_num) le_rfl hρ hE hz hs
  obtain ⟨C, hC, H₂⟩ := H 2 (by decide)
  refine ⟨κ/2, k, b, ε, C, half_pos hp, lt_of_lt_of_le (by positivity) hsk,
    hk, by linarith, hε, hC, ?_⟩
  intro X Y δ K hδ hδε _ j hx hy hxy
  have ho := (H₂ X Y δ 0 j K _ hδ hδε le_rfl hη.le hx hy hxy).2.2.2.1
  let U := item5Difference (Y.connectedOutput j) (X.connectedOutput j)
  have hscale (l) : 0 < infraredScale D.shell l :=
    div_pos D.shell.dStar.property (by positivity)
  rw [← hD]
  refine (p180CountCost_le_of_item5 U (b := d) hp.le (hscale j)).trans ?_
  have hc := item5JointSectorMass_double_le U κ d _ (zero_le_one.trans hd) (hscale (j+1)) 0 1
  rw [show 2 * infraredScale D.shell (j+1) = infraredScale D.shell j by
        rw [infraredScale_succ]; ring] at hc
  norm_num only [Nat.cast_add, Nat.cast_one, one_add_one_eq_two, sub_self,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hc
  refine hc.trans (ho.trans_eq ?_)
  congr 1
  simp only [activities, Packet3.memory, decay_pow, tsub_zero, mul_zero,
    zero_mul, Real.rpow_zero, mul_one, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intros
    ring

/-- A calibrated pair read uses the actual Taylor polarization and a convergent sum. -/
def p180Item5Read (v : ℂ) {D : KernelChart} (X : Item5PrescribedExpansion D)
    (j : ℕ) (i t : Fin 3) (p : E) (b : ℂ) : Prop :=
  HasSum (fun z : Z => heightTestPhase p (-z) *
    (2 * (v * p180Item5Pair (X.connectedOutput j) ![i,t] z))) b

/-- If the full reference has already been sampled, all remaining marks
are on the shared lattice. The plane identification is still required. -/
theorem p180MarkedBudget_of_item5
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {g r : ℝ} (hr : 0 < r)
    {c : Fin 3 → Bool → ℂ} {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hU : Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c U)
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hlat : T.ShellPointwise) (v : ℂ)
    (hY : ∀ j i t p, p ∈ Metric.ball 0 r → ∀ b,
      HasSum (fun z : Z => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) b →
      p180Item5Read v Y j i t p b)
    (hX : ∀ j i t p, p ∈ Metric.ball 0 r → p180Item5Read v X j i t p (U j i t (packet8Refl p)))
    {a : ℝ} (ha : 0 < a) (K : ℝ≥0)
    (hcost : ∀ j, p180CountCost a (infraredScale T.native.shell j) (fun _ : Unit =>
      p180Item5Pair (item5Difference (Y.connectedOutput j) (X.connectedOutput j))) ≤
        ENNReal.ofReal ((K : ℝ) * (decay (1/4)^j +
          ∑ t ∈ Finset.range (j+1), decay (1/4)^(j-t) * decay (1/32)^t))) :
    ∃ (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (P : ℕ → Packet9ScalarGroups 1 E)
      (Q : ℕ → Fin 3 → Fin 3 → E → ℂ), 0 < r ∧
      selectedLatticeMarkedExpansion T r L Q ∧ selectedPlaneMarkedExpansion T g r c U P Q ∧
      Packet8MarkedWeightedBudget T.native.shell a B L P := by
  let s := infraredScale T.native.shell
  let f₀ := fun j (_ : Unit) =>
    p180Item5Pair (item5Difference (Y.connectedOutput j) (X.connectedOutput j))
  let f := fun j u c z => v * f₀ j u c z
  let K' : ℝ≥0 := ⟨‖v‖ * K, mul_nonneg (norm_nonneg _) K.property⟩
  have hsc (j) : p180CountCost a (s j) (f j) ≤
      ENNReal.ofReal ((K' : ℝ) * (decay (1/4)^j +
        ∑ t ∈ Finset.range (j+1), decay (1/4)^(j-t) * decay (1/32)^t)) := by
    have he : p180CountCost a (s j) (f j) = ‖v‖ₑ * p180CountCost a (s j) (f₀ j) := by
      simp only [p180CountCost, f, enorm_mul, mul_assoc, ENNReal.tsum_mul_left, Finset.mul_sum]
    rw [he, show (K' : ℝ) = ‖v‖ * (K : ℝ) from rfl, mul_assoc ‖v‖,
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact mul_le_mul' le_rfl (hcost j)
  have hfin (j) : p180CountCost a (s j) (f j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsc j)
  have hj (j) := p180Joint_of_countCost ha (f j) (hfin j)
  choose L hpos hbase hm hread _ using fun j => p180PairGroup_of_cost
    packet9ScalarLatticePosition (measurable_of_countable _) ha
    (fun u col => Measure.count.withDensityᵥ (f j u col)) ((hj j).2.trans_ne (hfin j))
  let P := p180Groups (n := 0) (X := E) id measurable_id (fun t => Fin.elim0 t)
  have hconv : Packet8MarkedConvolutionBudget T.native.shell a K' L (fun _ => P) := by
    intro j
    have hzero : P.mass a (s j) = 0 := by
      simp [P, p180Groups, Packet9ScalarGroups.mass]
    change (L j).mass a (s j) + P.mass a (s j) ≤ _
    rw [hzero, add_zero]
    exact (hm j).trans ((hj j).2.le.trans (hsc j))
  obtain ⟨B, hB⟩ := hconv.weighted
  refine ⟨B, L, fun _ => P, fun j i t p => U j i t (packet8Refl p), hr,
    ⟨fun j => ⟨hpos j, hbase j inferInstance⟩, ?_⟩, ⟨hU, fun _ => rfl, ?_⟩, hB⟩
  · intro j i t p hp
    apply hread j
    let R := fun z => 2 * f j () ![i,t] z
    have h := p180CountRows_of_joint (fun u => f j u ![i,t]) R ((hj j).1 ![i,t]) (by
      intro z
      simp [R])
    have hlat' : Summable (fun z : Z => heightTestPhase p (-z) *
        T.shellPair j ![(z,i),(0,t)]) := by
      apply Summable.of_norm
      simpa only [norm_mul, norm_heightTestPhase, one_mul] using hlat.summable j i t
    have hsum := HasSum.sub (hY j i t p hp _ hlat'.hasSum) (hX j i t p hp)
    have heq : latticeMultiplier R p =
        latticeMultiplier (fun z : Z => T.shellPair j ![(z,i),(0,t)]) p -
          U j i t (packet8Refl p) := by
      unfold latticeMultiplier
      rw [← hsum.tsum_eq]
      apply tsum_congr
      intro z
      simp only [R, f, f₀, p180Item5Pair, item5Difference, mul_sub]
    rw [← heq]
    exact h.2.2.2 p
  · intro j i t p _
    dsimp only
    rw [pairGroupHasSum, sub_self]
    let k := packet8Refl p
    let q : E := WithLp.toLp 2 ![k.1, k.2]
    have h := hasSum_fintype (fun u : Fin 0 => pairRowFourier P ![i,t] u q)
    rw [Finset.sum_of_isEmpty] at h
    exact h

/-- Pointwise output at the native chart, with a common inverse source scale. -/
theorem p180MarkedBudget_of_f54Runs
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {g r : ℝ} (hr : 0 < r)
    {c : Fin 3 → Bool → ℂ} {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hU : Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c U)
    (hlat : T.ShellPointwise)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    ∃ k b ε : ℝ, 0 < k ∧ k ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε ∧
    ∀ (X Y : Item5PrescribedExpansion D) (δ K : ℝ) (v : ℂ), 0 ≤ δ → δ ≤ ε → 0 ≤ K →
      (∀ j, X.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
      (∀ j, Y.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
      (∀ j, X.DifferenceBudget Y k b ρ c₁ cΓ 1 0 K (fun t => K * decay (1/32)^t) j) →
      (∀ j i t p, p ∈ Metric.ball 0 r → ∀ u,
        HasSum (fun z : Z => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
        p180Item5Read v Y j i t p u) →
      (∀ j i t p, p ∈ Metric.ball 0 r → p180Item5Read v X j i t p (U j i t (packet8Refl p))) →
      ∃ (a : ℝ) (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (P : ℕ → Packet9ScalarGroups 1 E)
        (Q : ℕ → Fin 3 → Fin 3 → E → ℂ), 0 < a ∧
        selectedLatticeMarkedExpansion T r L Q ∧ selectedPlaneMarkedExpansion T g r c U P Q ∧
        Packet8MarkedWeightedBudget T.native.shell a B L P := by
  intro D
  obtain ⟨a,k,b,ε,C,ha,hk,hk',hb',hε,hC,H⟩ :=
    p180Item5Cost_of_f54 D T.native rfl rfl h₁ hΓ hκ hρ hE hz hs
  refine ⟨k,b,ε,hk,hk',hb',hε,?_⟩
  intro X Y δ K v hδ hδε hK h₁X h₁Y hxy hY hX
  obtain ⟨B,L,P,Q,_,h⟩ := p180MarkedBudget_of_item5 T hr hU X Y hlat v hY hX ha
    ⟨C*K, mul_nonneg hC.le hK⟩
    (fun j => H X Y δ K hδ hδε hK j (h₁X j) (h₁Y j) (hxy j))
  exact ⟨a,B,L,P,Q,ha,h⟩

/-- One initial C.3 leaf, including arbitrary source slots and reciprocal sectors. -/
theorem p180F54Sample_of_reciprocal
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (n : ℕ)
    (q : Fin (n+1) → ℝ × ℝ) (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G 0)
    (hr : InfraredReciprocalMomentum (∑ i, q i))
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let ν := μ.map (fun x => e ∘ x)
    let k := (jetF54SamplingKernel G).kernel G.shell 0
    HasSum (fun y : RGAnchoredPositionTuple n => referencePlanar_sampledValue k ν y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      (if ∑ i, q i = 0 then ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] else 0) := by
  intro P e ν k
  split
  next hz =>
    obtain ⟨hf, he⟩ := packet7C3PlaneSample_fourier G s hs 0 n q hq hz μ hpin
    exact he ▸ hf.hasSum
  next hz =>
    have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    obtain ⟨hf, he⟩ := packet7C3_pinnedSample_fourier_zero_of_nonzeroReciprocal G 0 n q hq hr hz ν
      (referencePlanar_positionMap_pin e 0 μ hpin)
    exact he ▸ hf.hasSum

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
