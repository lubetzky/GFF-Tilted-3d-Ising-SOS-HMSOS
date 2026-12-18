-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTranslation
public import TiltedIsing.Impl.Reference.GMT17PureLocalRiemannSum
public import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-!
# The rooted integrand of the two-point readout of the first step

Clause (i) of the construction lemma at the first step, two-point readouts. After
the rooting of `GMT17PureLocalTranslation`, the order-`(r+1)` readout term of the two-point kernel
`ŵ_{2,ω}(k)` at a minimal mode `k = p_n` is `(t^{r+1}/(r+1)!) (L/N)^{2r} Σ_{τ'} f_L(y_{τ'})`, where
`y_{τ'}` is the centred grid tuple of the `r` free vertices (the root at the origin) and
`f_L = pairIntegrand r ω G_L p_n`: the sum over formal leg pairs `S` of the formal cumulant
coordinate at the local covariance `δ_{ωω'} G_L^ω(y_{v'} - y_v)` times the explicit leg factor
`e^{i p_n·(y_{v₁} - y_{v₀})}` (`coord_rootedCumulant_pair`). This file proves the two analytic
inputs of the Riemann-sum limit `tendsto_gridSum`:

* the volume-uniform majorant `‖f_L(y)‖ ≤ K (1+‖y‖)^{-q}` at every grid tuple, for every `q`
 (`norm_pairIntegrand_grid_le`): the BBF + Gram–Hadamard bound of the formal cumulant (GMT17
 §6.1, A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1406.7710; D. Brydges, *A short
 course on cluster expansions*, 1984) with the circle-distance decay of `GMT17PureLocalDecayPow`
 on every tree line, and the root paths of the tree;
* continuous convergence `f_L(y_L) → f_∞(y)` (`tendsto_pairIntegrand`), with `f_∞` the same
 expression at the planar propagator `Ĝ` and zero momentum, from the image comparison
 `|G_L - Ĝ| ≤ C′/L²` (GMT20 App. B, arXiv:1904.07526, (B.9)) and continuity.

## Statement

* `coord_rootedCumulant_pair` (PROVEN): `(L²)² coord_{pair(n,ω)} κ(cons c τ') =
 pairIntegrand r ω G_L p_n (y_{τ'})` for `L ≠ 0`, `N > 0`, `c` the centre of the grid.
* `norm_pairIntegrand_grid_le` (PROVEN, premise `0 < c₀`): for all `r, q` one `K ≥ 0` with
 `‖pairIntegrand r ω G_L p (y_{τ'})‖ ≤ K ((1+‖y_{τ'}‖)^q)⁻¹` for all `L ≥ 1`, `N > 0`, `ω`, `p`,
 `τ'`.
* `tendsto_pairIntegrand` (PROVEN, premise `0 < c₀`): if `q_L → u` and `p_L → 0` then
 `pairIntegrand r ω G_L p_L (q_L) → pairIntegrand r ω Ĝ 0 u`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The plane wave `e^{i p·d}`. -/
noncomputable def phaseExp (p d : ℝ × ℝ) : ℂ := Complex.exp (Complex.I * (momentumPairing p d : ℂ))

theorem norm_phaseExp (p d : ℝ × ℝ) : ‖phaseExp p d‖ = 1 := by
  unfold phaseExp
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phaseExp_zero_left (d : ℝ × ℝ) : phaseExp 0 d = 1 := by
  simp [phaseExp, momentumPairing]

theorem continuous_phaseExp : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => phaseExp x.1 x.2 := by
  unfold phaseExp momentumPairing
  fun_prop

/-- **Root paths in one coordinate** (PROVEN): `cd_L(X_v - X_0) ≤ dist(0,v) Σ_lines cd_L(line)`. -/
theorem circDist_root_le_of_tree (L : ℝ) {r : ℕ} (X : Fin (r + 1) → ℝ)
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) (v : Fin (r + 1)) :
    circDist L (X v - X 0) ≤ (firstTreeWickGraph S.val).dist 0 v *
      ∑ j : Fin r, circDist L (X j.succ - X (firstTreeLabelledParent S j)) := by
  have hT : 0 ≤ ∑ j : Fin r, circDist L (X j.succ - X (firstTreeLabelledParent S j)) :=
    Finset.sum_nonneg fun _ _ => circDist_nonneg _ _
  induction hk : (firstTreeWickGraph S.val).dist 0 v using Nat.strong_induction_on generalizing v
    with
  | _ k ih =>
    by_cases hv : v = 0
    · subst hv
      have : circDist L (X 0 - X 0) ≤ 0 := by simpa using circDist_le_abs L 0
      exact this.trans (by positivity)
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
      have hspec := firstTreeLabelledParent_spec S j
      set p := firstTreeLabelledParent S j
      have hlt : (firstTreeWickGraph S.val).dist 0 p < k := by omega
      have hp := ih _ hlt p rfl
      have hline : circDist L (X j.succ - X p) ≤
          ∑ j : Fin r, circDist L (X j.succ - X (firstTreeLabelledParent S j)) :=
        Finset.single_le_sum (f := fun j' : Fin r => circDist L (X j'.succ -
          X (firstTreeLabelledParent S j'))) (fun _ _ => circDist_nonneg _ _) (Finset.mem_univ j)
      have hsplit : X j.succ - X 0 = (X j.succ - X p) + (X p - X 0) := by ring
      rw [hsplit]
      refine (circDist_add_le L _ _).trans ?_
      have hk' : (k : ℝ) = ((firstTreeWickGraph S.val).dist 0 p : ℝ) + 1 := by
        exact_mod_cast (by omega : k = (firstTreeWickGraph S.val).dist 0 p + 1)
      rw [hk']
      nlinarith

theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun j _ => ha j
    nlinarith [ha i]

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### Rooted real positions -/

/-- The rooted positions: the root at the origin, the free vertices at `y`. -/
def rootedPos {r : ℕ} (y : Fin r → ℝ × ℝ) : Fin (r + 1) → ℝ × ℝ := Fin.cons 0 y

/-- The local covariance `δ_{ωω'} G_ω(Y_{v'} - Y_v)` at real positions. -/
noncomputable def realCovariance (r : ℕ) (G : ℤˣ → ℝ × ℝ → ℂ) (Y : Fin (r + 1) → ℝ × ℝ) :
    Matrix (Fin (locDim r)) (Fin (locDim r)) ℂ :=
  fun p p' => if ((locEquiv r).symm p).2 = ((locEquiv r).symm p').2 then
    G ((locEquiv r).symm p).2 (Y ((locEquiv r).symm p').1 - Y ((locEquiv r).symm p).1) else 0

theorem realCovariance_sub_const (r : ℕ) (G : ℤˣ → ℝ × ℝ → ℂ) (Y : Fin (r + 1) → ℝ × ℝ)
    (a : ℝ × ℝ) : realCovariance r G (fun v => Y v - a) = realCovariance r G Y := by
  ext p p'
  simp only [realCovariance, sub_sub_sub_cancel_right]

theorem localCovariance_eq_real (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N) :
    P.localCovariance c0 L N r τ =
      realCovariance r (fun w => P.positionPropagator c0 L 0 0 w) fun v => samplePoint L N (τ v) := by
  ext p p'
  simp only [localCovariance, probeCovariance, locGlobal, Equiv.symm_apply_apply, realCovariance]

/-- The centre `(⌊N/2⌋, ⌊N/2⌋)` of the sample grid. -/
def gridCentre (N : ℕ) (hN : 0 < N) : Fin N × Fin N :=
  (⟨N / 2, Nat.div_lt_self hN (by norm_num)⟩, ⟨N / 2, Nat.div_lt_self hN (by norm_num)⟩)

theorem samplePoint_sub_gridCentre (L : ℝ) {N : ℕ} (hN : 0 < N) (j : Fin N × Fin N) :
    samplePoint L N j - samplePoint L N (gridCentre N hN) = centredPoint L N j := by
  simp only [samplePoint, gridCentre, centredPoint, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem samplePoint_cons_sub (L : ℝ) {N r : ℕ} (hN : 0 < N) (τ' : Fin r → Fin N × Fin N) :
    (fun v => samplePoint L N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) v) -
      samplePoint L N (gridCentre N hN)) = rootedPos (gridTuple L N τ') := by
  funext v
  refine Fin.cases ?_ (fun k => ?_) v
  · simp [rootedPos]
  · simp only [Fin.cons_succ, rootedPos, gridTuple]
    exact samplePoint_sub_gridCentre L hN (τ' k)

theorem localCovariance_rooted_eq (L : ℝ) {N r : ℕ} (hN : 0 < N) (τ' : Fin r → Fin N × Fin N) :
    P.localCovariance c0 L N r (Fin.cons (gridCentre N hN) τ') =
      realCovariance r (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos (gridTuple L N τ')) := by
  rw [localCovariance_eq_real, ← samplePoint_cons_sub L hN τ', realCovariance_sub_const]

/-! ### The two-point leg factor -/

/-- The type indicator of a leg pair for the two-point coordinate of chirality `ω`: the first leg
is `φ^-_ω`, the second `φ^+_ω`. -/
noncomputable def legPairInd (w : ℤˣ) (ℓa ℓb : Fin 4) : ℂ :=
  if (legPlus ℓa = false ∧ legChir ℓa = w) ∧ (legPlus ℓb = true ∧ legChir ℓb = w) then 1 else 0

theorem norm_legPairInd_le (w : ℤˣ) (ℓa ℓb : Fin 4) : ‖legPairInd w ℓa ℓb‖ ≤ 1 := by
  unfold legPairInd; split_ifs <;> simp

/-- The leg factor of the two-point readout on a formal monomial `S` at momentum `p`. -/
noncomputable def pairFactor (r : ℕ) (w : ℤˣ) (p : ℝ × ℝ) (Y : Fin (r + 1) → ℝ × ℝ)
    (S : Finset (Fin (2 * (2 * (r + 1))))) : ℂ :=
  if h : S.card = 2 then
    legPairInd w (quarticLeg (occOf r (S.orderEmbOfFin h 0)))
        (quarticLeg (occOf r (S.orderEmbOfFin h 1))) *
      phaseExp p (Y (quarticOwner r (occOf r (S.orderEmbOfFin h 1))) -
        Y (quarticOwner r (occOf r (S.orderEmbOfFin h 0)))) -
    legPairInd w (quarticLeg (occOf r (S.orderEmbOfFin h 1)))
        (quarticLeg (occOf r (S.orderEmbOfFin h 0))) *
      phaseExp p (Y (quarticOwner r (occOf r (S.orderEmbOfFin h 0))) -
        Y (quarticOwner r (occOf r (S.orderEmbOfFin h 1))))
  else 0

theorem pairFactor_sub_const (r : ℕ) (w : ℤˣ) (p : ℝ × ℝ) (Y : Fin (r + 1) → ℝ × ℝ)
    (a : ℝ × ℝ) (S : Finset (Fin (2 * (2 * (r + 1))))) :
    pairFactor r w p (fun v => Y v - a) S = pairFactor r w p Y S := by
  unfold pairFactor
  simp only [sub_sub_sub_cancel_right]

theorem norm_pairFactor_le (r : ℕ) (w : ℤˣ) (p : ℝ × ℝ) (Y : Fin (r + 1) → ℝ × ℝ)
    (S : Finset (Fin (2 * (2 * (r + 1))))) : ‖pairFactor r w p Y S‖ ≤ 2 := by
  unfold pairFactor
  split_ifs with h
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_phaseExp, norm_phaseExp, mul_one, mul_one]
    linarith [norm_legPairInd_le w (quarticLeg (occOf r (S.orderEmbOfFin h 0)))
        (quarticLeg (occOf r (S.orderEmbOfFin h 1))),
      norm_legPairInd_le w (quarticLeg (occOf r (S.orderEmbOfFin h 1)))
        (quarticLeg (occOf r (S.orderEmbOfFin h 0)))]
  · simp

/-- **The two-point coordinate of a mapped formal monomial** (PROVEN). -/
theorem coord_legPair_map_monomial {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (r : ℕ)
    (τ : Fin (r + 1) → Fin N × Fin N) (w : ℤˣ) (n : {n // n ∈ irModes c0 L})
    (S : Finset (Fin (2 * (2 * (r + 1))))) :
    (L : ℂ) ^ 4 * (monomialBasis _).coord (legPair c0 w n)
        (ExteriorAlgebra.map (tupleExternalMap c0 L N r τ) (monomialBasis _ S)) =
      pairFactor r w (adaptedMode L n.1) (fun v => samplePoint L N (τ v)) S := by
  have hL4 : (L : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL)
  by_cases h : S.card = 2
  · have hmono := monomialBasis_eq_ιMulti h (S.orderEmbOfFin h).strictMono
      (fun k => Finset.orderEmbOfFin_mem S h k)
    rw [hmono, ιMulti_two, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
      legPair, coord_pair_ι_mul_ι (legIndex_false_lt_true c0 w n),
      tupleExternalMap_apply_single, tupleExternalMap_apply_single,
      legExternal_pair_mul c0 hL hN, legExternal_pair_mul' c0 hL hN]
    have key : ∀ (c : Prop) [Decidable c],
        (L : ℂ) ^ 4 * (if c then ((L : ℂ) ^ 4)⁻¹ else 0) = if c then 1 else 0 := by
      intro c _
      split_ifs <;> simp [hL4]
    unfold pairFactor
    rw [dite_eq_left h]
    simp only [mul_sub, ← mul_assoc, key, legPairInd, phaseExp]
  · rw [TwoBlock.monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti,
      coord_ιMulti_eq_zero_of_card_ne _ (by rw [legPair_card]; exact Ne.symm h)]
    unfold pairFactor
    rw [dite_eq_right h, mul_zero]

/-! ### The rooted integrand -/

/-- The rooted two-point integrand at propagator `G` and momentum `p`. -/
noncomputable def pairIntegrand (r : ℕ) (w : ℤˣ) (G : ℤˣ → ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (y : Fin r → ℝ × ℝ) : ℂ :=
  ∑ S, (monomialBasis _).coord S (formalCumulant r (realCovariance r G (rootedPos y))) *
    pairFactor r w p (rootedPos y) S

/-- **The rooted two-point coordinate as the rooted integrand** (PROVEN). -/
theorem coord_rootedCumulant_pair {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (r : ℕ)
    (τ' : Fin r → Fin N × Fin N) (n : {n // n ∈ irModes c0 L}) (w : ℤˣ) :
    ((L : ℂ) ^ 2) ^ 2 * (monomialBasis _).coord (pairSet (irEquiv c0 L (n, w)))
        (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
          (fun i => probeVertex c0 L N ((Fin.cons (gridCentre N hN) τ' :
            Fin (r + 1) → Fin N × Fin N) i))) =
      pairIntegrand r w (fun w => P.positionPropagator c0 L 0 0 w) (adaptedMode L n.1)
        (gridTuple L N τ') := by
  have hT : pairSet (irEquiv c0 L (n, w)) = legPair c0 w n := by
    rw [pairSet, legPair, phiIdx'_eq_legIndex, phiIdx'_eq_legIndex]
  rw [P.probeTupleCumulant_eq_formal c0 L N r, coord_map_eq_sum, Finset.mul_sum, hT,
    P.localCovariance_rooted_eq c0 L hN τ']
  unfold pairIntegrand
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← pow_mul, show 2 * 2 = 4 from rfl, mul_left_comm,
    coord_legPair_map_monomial c0 hL hN, ← samplePoint_cons_sub L hN τ', pairFactor_sub_const]

/-! ### The volume-uniform majorant -/

/-- The circle weight `((1 + cd_L(d₁))^q (1 + cd_L(d₂))^q)⁻¹`. -/
noncomputable def circWeight (L : ℝ) (q : ℕ) (d : ℝ × ℝ) : ℝ :=
  ((1 + circDist L d.1) ^ q * (1 + circDist L d.2) ^ q)⁻¹

theorem circFactor_pos (L : ℝ) (q : ℕ) (d : ℝ × ℝ) :
    0 < (1 + circDist L d.1) ^ q * (1 + circDist L d.2) ^ q :=
  mul_pos (pow_pos (by linarith [circDist_nonneg L d.1]) _)
    (pow_pos (by linarith [circDist_nonneg L d.2]) _)

theorem circWeight_nonneg (L : ℝ) (q : ℕ) (d : ℝ × ℝ) : 0 ≤ circWeight L q d :=
  inv_nonneg.mpr (circFactor_pos L q d).le

theorem circWeight_neg (L : ℝ) (q : ℕ) (d : ℝ × ℝ) : circWeight L q (-d) = circWeight L q d := by
  simp only [circWeight, Prod.fst_neg, Prod.snd_neg, circDist_neg]

theorem norm_probeCovariance_le {L : ℝ} {N : ℕ} {q : ℕ} {Kq : ℝ} (hK0 : 0 ≤ Kq)
    (hK : ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖P.positionPropagator c0 L 0 0 w x‖ *
      ((1 + circDist L x.1) ^ q * (1 + circDist L x.2) ^ q) ≤ Kq) (a a' : ProbeSite N) :
    ‖P.probeCovariance c0 L N (probeEquiv N a) (probeEquiv N a')‖ ≤
      Kq * circWeight L q (samplePoint L N a'.1 - samplePoint L N a.1) := by
  simp only [probeCovariance, Equiv.symm_apply_apply]
  split_ifs
  · rw [circWeight, ← div_eq_mul_inv, le_div_iff₀ (circFactor_pos _ _ _)]
    exact hK _ _
  · rw [norm_zero]
    exact mul_nonneg hK0 (circWeight_nonneg _ _ _)

theorem firstTreeSupportEdge_vertexSupport_le {L : ℝ} {N : ℕ} {q : ℕ} {Kq : ℝ} (hK0 : 0 ≤ Kq)
    (hK : ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖P.positionPropagator c0 L 0 0 w x‖ *
      ((1 + circDist L x.1) ^ q * (1 + circDist L x.2) ^ q) ≤ Kq) (y₁ y₂ : Fin N × Fin N) :
    firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
        (vertexSupport N y₁) (vertexSupport N y₂) ≤
      ENNReal.ofReal (16 * Kq * circWeight L q (samplePoint L N y₂ - samplePoint L N y₁)) := by
  set W := circWeight L q (samplePoint L N y₂ - samplePoint L N y₁)
  have hW : 0 ≤ W := circWeight_nonneg _ _ _
  have hterm : ∀ a ∈ vertexSupport N y₁, ∀ a' ∈ vertexSupport N y₂,
      2 * P.probeTupleKernel c0 L N a a' ≤ ENNReal.ofReal (4 * Kq * W) := by
    intro a ha a' ha'
    have ha1 : a.1 = y₁ := by
      simp only [vertexSupport, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rfl
    have ha1' : a'.1 = y₂ := by
      simp only [vertexSupport, Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with rfl | rfl <;> rfl
    have h1 := P.norm_probeCovariance_le c0 hK0 hK a a'
    have h2 := P.norm_probeCovariance_le c0 hK0 hK a' a
    rw [ha1, ha1'] at h1 h2
    rw [show samplePoint L N y₁ - samplePoint L N y₂ = -(samplePoint L N y₂ - samplePoint L N y₁)
      by abel, circWeight_neg] at h2
    rw [probeTupleKernel, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  calc firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
        (vertexSupport N y₁) (vertexSupport N y₂)
      ≤ ∑ _a ∈ vertexSupport N y₁, ∑ _a' ∈ vertexSupport N y₂, ENNReal.ofReal (4 * Kq * W) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => hterm a ha a' ha'
    _ = ENNReal.ofReal (16 * Kq * W) := by
        rw [Finset.sum_const, Finset.sum_const, card_vertexSupport, card_vertexSupport,
          nsmul_eq_mul, nsmul_eq_mul, show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

theorem abs_centredPoint_fst_le {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N) (j : Fin N × Fin N) :
    |(centredPoint L N j).1| ≤ L / 2 ∧ |(centredPoint L N j).2| ≤ L / 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ k : Fin N, |((k : ℕ) : ℝ) - ((N / 2 : ℕ) : ℝ)| ≤ (N : ℝ) / 2 := by
    intro k
    have hk := k.isLt
    have h1 : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    have h2 : N ≤ 2 * (N / 2) + 1 := by omega
    have e1 : (2 * ((N / 2 : ℕ) : ℝ)) ≤ N := by exact_mod_cast h1
    have e2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    have e3 : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have e4 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hscale : ∀ k : Fin N, |L / N * (((k : ℕ) : ℝ) - ((N / 2 : ℕ) : ℝ))| ≤ L / 2 := by
    intro k
    rw [abs_mul, abs_of_nonneg (div_nonneg hL hNr.le)]
    calc L / N * |((k : ℕ) : ℝ) - ((N / 2 : ℕ) : ℝ)| ≤ L / N * ((N : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (key k) (div_nonneg hL hNr.le)
      _ = L / 2 := by field_simp
  exact ⟨hscale j.1, hscale j.2⟩

/-- **The tree product of circle weights is dominated by the rooted decay** (PROVEN). -/
theorem prod_circWeight_le {L : ℝ} (hL : 0 ≤ L) {N r : ℕ} (hN : 0 < N) (q : ℕ)
    (τ' : Fin r → Fin N × Fin N)
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) :
    ∏ j : Fin r, circWeight L q
        (samplePoint L N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) j.succ) -
          samplePoint L N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
            (firstTreeLabelledParent S j))) ≤
      (((r : ℝ) + 1) ^ 2) ^ q * ((1 + ‖gridTuple L N τ'‖) ^ q)⁻¹ := by
  set τ : Fin (r + 1) → Fin N × Fin N := Fin.cons (gridCentre N hN) τ' with hτ
  set X₁ : Fin (r + 1) → ℝ := fun v => (samplePoint L N (τ v)).1
  set X₂ : Fin (r + 1) → ℝ := fun v => (samplePoint L N (τ v)).2
  set D₁ : Fin r → ℝ := fun j => circDist L (X₁ j.succ - X₁ (firstTreeLabelledParent S j))
  set D₂ : Fin r → ℝ := fun j => circDist L (X₂ j.succ - X₂ (firstTreeLabelledParent S j))
  have hD₁ : ∀ j, 0 ≤ D₁ j := fun j => circDist_nonneg _ _
  have hD₂ : ∀ j, 0 ≤ D₂ j := fun j => circDist_nonneg _ _
  set Q₁ := ∏ j, (1 + D₁ j)
  set Q₂ := ∏ j, (1 + D₂ j)
  have hQ₁ : 1 + ∑ j, D₁ j ≤ Q₁ := one_add_sum_le_prod _ _ hD₁
  have hQ₂ : 1 + ∑ j, D₂ j ≤ Q₂ := one_add_sum_le_prod _ _ hD₂
  have hS₁ : 0 ≤ ∑ j, D₁ j := Finset.sum_nonneg fun j _ => hD₁ j
  have hS₂ : 0 ≤ ∑ j, D₂ j := Finset.sum_nonneg fun j _ => hD₂ j
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpos : ∀ v : Fin r, |(gridTuple L N τ' v).1| ≤ r * ∑ j, D₁ j ∧
      |(gridTuple L N τ' v).2| ≤ r * ∑ j, D₂ j := by
    intro v
    have hy : gridTuple L N τ' v = samplePoint L N (τ v.succ) - samplePoint L N (τ 0) := by
      simp only [hτ, Fin.cons_succ, Fin.cons_zero, gridTuple]
      exact (samplePoint_sub_gridCentre L hN (τ' v)).symm
    obtain ⟨hb1, hb2⟩ := abs_centredPoint_fst_le hL hN (τ' v)
    have hdist : ((firstTreeWickGraph S.val).dist 0 v.succ : ℝ) ≤ r := by
      exact_mod_cast firstTreeWickGraph_dist_le S v.succ
    have r1 := circDist_root_le_of_tree L X₁ S v.succ
    have r2 := circDist_root_le_of_tree L X₂ S v.succ
    have e1 : (gridTuple L N τ' v).1 = X₁ v.succ - X₁ 0 := by rw [hy]; rfl
    have e2 : (gridTuple L N τ' v).2 = X₂ v.succ - X₂ 0 := by rw [hy]; rfl
    have c1 : circDist L (gridTuple L N τ' v).1 = |(gridTuple L N τ' v).1| :=
      circDist_eq_abs hL hb1
    have c2 : circDist L (gridTuple L N τ' v).2 = |(gridTuple L N τ' v).2| :=
      circDist_eq_abs hL hb2
    rw [e1] at c1
    rw [e2] at c2
    rw [e1, e2, ← c1, ← c2]
    exact ⟨r1.trans (mul_le_mul_of_nonneg_right hdist hS₁),
      r2.trans (mul_le_mul_of_nonneg_right hdist hS₂)⟩
  have hnorm : 1 + ‖gridTuple L N τ'‖ ≤ ((r : ℝ) + 1) ^ 2 * (Q₁ * Q₂) := by
    have hQpos : 1 ≤ ((r : ℝ) + 1) ^ 2 * (Q₁ * Q₂) := by
      have : 1 ≤ Q₁ * Q₂ := by nlinarith
      nlinarith
    have hle : ‖gridTuple L N τ'‖ ≤ ((r : ℝ) + 1) ^ 2 * (Q₁ * Q₂) - 1 := by
      refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun v => ?_
      obtain ⟨h1, h2⟩ := hpos v
      have hn : ‖gridTuple L N τ' v‖ ≤ |(gridTuple L N τ' v).1| + |(gridTuple L N τ' v).2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (by linarith [abs_nonneg (gridTuple L N τ' v).2])
          (by linarith [abs_nonneg (gridTuple L N τ' v).1])
      have a1 : 1 + |(gridTuple L N τ' v).1| ≤ ((r : ℝ) + 1) * Q₁ := by nlinarith
      have a2 : 1 + |(gridTuple L N τ' v).2| ≤ ((r : ℝ) + 1) * Q₂ := by nlinarith
      have hab := mul_le_mul a1 a2 (by positivity) (by nlinarith)
      nlinarith [abs_nonneg (gridTuple L N τ' v).1, abs_nonneg (gridTuple L N τ' v).2]
    linarith
  have hprod : ∏ j : Fin r, circWeight L q (samplePoint L N (τ j.succ) -
      samplePoint L N (τ (firstTreeLabelledParent S j))) = ((Q₁ * Q₂) ^ q)⁻¹ := by
    simp only [circWeight, Prod.fst_sub, Prod.snd_sub, Finset.prod_inv_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow, Q₁, Q₂, D₁, D₂, X₁, X₂, mul_pow]
  rw [hprod]
  have hQ : 0 < Q₁ * Q₂ := by nlinarith
  have h1y : 0 < 1 + ‖gridTuple L N τ'‖ := by positivity
  have hA' : 0 < (Q₁ * Q₂) ^ q := by positivity
  have hB' : 0 < (1 + ‖gridTuple L N τ'‖) ^ q := by positivity
  rw [show (((r : ℝ) + 1) ^ 2) ^ q * ((1 + ‖gridTuple L N τ'‖) ^ q)⁻¹ =
      (((r : ℝ) + 1) ^ 2) ^ q / (1 + ‖gridTuple L N τ'‖) ^ q by rw [div_eq_mul_inv],
    le_div_iff₀ hB', inv_mul_le_iff₀ hA']
  calc (1 + ‖gridTuple L N τ'‖) ^ q ≤ (((r : ℝ) + 1) ^ 2 * (Q₁ * Q₂)) ^ q :=
        pow_le_pow_left₀ h1y.le hnorm q
    _ = (Q₁ * Q₂) ^ q * (((r : ℝ) + 1) ^ 2) ^ q := by rw [mul_pow, mul_comm]

/-- **The volume-uniform majorant of the formal coordinates at a rooted grid tuple** (PROVEN,
premise `0 < c₀`): `Σ_S ‖coord_S formalCumulant‖ ≤ K (1+‖y‖)^{-q}`. -/
theorem sum_norm_coord_rooted_le (hc : 0 < c0) (r q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ (N : ℕ), 0 < N → ∀ (τ' : Fin r → Fin N × Fin N),
      ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos (gridTuple L N τ'))))‖ ≤
        K * ((1 + ‖gridTuple L N τ'‖) ^ q)⁻¹ := by
  obtain ⟨Kq, hKq0, hKq⟩ := P.norm_positionPropagator_zero_le_pow c0 hc q
  set A := P.rootedLegConst c0 1 ^ (4 * (r + 1))
  have hA : 0 ≤ A := pow_nonneg (P.rootedLegConst_nonneg c0 1) _
  set nT : ℝ := ((Finset.univ : Finset {S : Finset (ForestPair (Fin (r + 1))) //
    S ∈ wickSpanningTrees}).card : ℝ)
  refine ⟨A * (nT * ((16 * Kq) ^ r * (((r : ℝ) + 1) ^ 2) ^ q)), by positivity,
    fun L hL N hN τ' => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  set y := gridTuple L N τ'
  set B := (16 * Kq) ^ r * ((((r : ℝ) + 1) ^ 2) ^ q * ((1 + ‖y‖) ^ q)⁻¹)
  have hB0 : 0 ≤ B := by positivity
  have hz := P.sum_norm_coord_formalCumulant_le c0 hc hL hN r (Fin.cons (gridCentre N hN) τ')
  rw [P.localCovariance_rooted_eq c0 L hN τ'] at hz
  have htree : ∀ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
        (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
          (firstTreeLabelledParent S j)))
        (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) j.succ)) ≤
        ENNReal.ofReal B := by
    intro S
    calc _ ≤ ∏ j : Fin r, ENNReal.ofReal (16 * Kq * circWeight L q
            (samplePoint L N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) j.succ) -
              samplePoint L N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
                (firstTreeLabelledParent S j)))) :=
          Finset.prod_le_prod fun j _ =>
            P.firstTreeSupportEdge_vertexSupport_le c0 hKq0 (hKq L hL) _ _
      _ = ENNReal.ofReal ((16 * Kq) ^ r * ∏ j : Fin r, circWeight L q
            (samplePoint L N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) j.succ) -
              samplePoint L N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
                (firstTreeLabelledParent S j)))) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg (by positivity)
            (circWeight_nonneg _ _ _)), Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (prod_circWeight_le hL0 hN q τ' S) (by positivity))
  have hsumT : ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
        (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
          (firstTreeLabelledParent S j)))
        (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) j.succ)) ≤
        ENNReal.ofReal (nT * B) := by
    calc _ ≤ ∑ _S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ENNReal.ofReal B := Finset.sum_le_sum fun S _ => htree S
      _ = ENNReal.ofReal (nT * B) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ nT by positivity), ENNReal.ofReal_natCast]
  have hzR : ∑ S, ‖(monomialBasis _).coord S (formalCumulant r
      (realCovariance r (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖ ≤
      A * (nT * B) := by
    have h := hz.trans (mul_le_mul' le_rfl hsumT)
    rw [← ENNReal.ofReal_mul hA] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  refine hzR.trans (le_of_eq ?_)
  simp only [B]
  ring

/-- **The volume-uniform majorant of the rooted two-point integrand** (PROVEN, premise
`0 < c₀`). -/
theorem norm_pairIntegrand_grid_le (hc : 0 < c0) (r q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ (N : ℕ), 0 < N → ∀ (w : ℤˣ) (p : ℝ × ℝ)
      (τ' : Fin r → Fin N × Fin N),
      ‖pairIntegrand r w (fun w => P.positionPropagator c0 L 0 0 w) p (gridTuple L N τ')‖ ≤
        K * ((1 + ‖gridTuple L N τ'‖) ^ q)⁻¹ := by
  obtain ⟨K, hK0, hK⟩ := P.sum_norm_coord_rooted_le c0 hc r q
  refine ⟨2 * K, by positivity, fun L hL N hN w p τ' => ?_⟩
  set y := gridTuple L N τ'
  unfold pairIntegrand
  calc ‖∑ S, (monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y))) * pairFactor r w p (rootedPos y) S‖
      ≤ ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖ * 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_pairFactor_le _ _ _ _ _) (norm_nonneg _)
    _ = 2 * ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖ := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ 2 * (K * ((1 + ‖y‖) ^ q)⁻¹) := by gcongr; exact hK L hL N hN τ'
    _ = _ := by ring

/-! ### Continuous convergence -/

/-- **Continuous convergence of the first-shell propagator** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_positionPropagator_zero (hc : 0 < c0) (w : ℤˣ) {d : ℝ → ℝ × ℝ} {d₀ : ℝ × ℝ}
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun L => P.positionPropagator c0 L 0 0 w (d L)) atTop
      (𝓝 (shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) d₀)) := by
  obtain ⟨C', hC', hcomp⟩ := P.norm_positionPropagator_zero_sub_planar_le c0 hc
  have hG := ((P.continuous_planarShell c0 hc w).tendsto d₀).comp hd
  have hsmall : ∀ᶠ L in atTop, ‖d L - d₀‖ ≤ 1 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hd).eventually (ge_mem_nhds one_pos)
    exact this
  have hdiff : Tendsto (fun L => P.positionPropagator c0 L 0 0 w (d L) -
      shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) (d L)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun L : ℝ => C' / L ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hsmall, eventually_ge_atTop (2 * ‖d₀‖ + 2)] with L hL hL'
    have hn : ‖d L‖ ≤ ‖d₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (d L) d₀
      linarith
    have h1 : |(d L).1| ≤ ‖d L‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have h2 : |(d L).2| ≤ ‖d L‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    exact hcomp L (by linarith [norm_nonneg d₀]) w (d L) (by linarith) (by linarith)
  simpa using hdiff.add hG

theorem tendsto_realCovariance (hc : 0 < c0) {r : ℕ} {Y : ℝ → Fin (r + 1) → ℝ × ℝ}
    {Y₀ : Fin (r + 1) → ℝ × ℝ} (hY : Tendsto Y atTop (𝓝 Y₀)) :
    Tendsto (fun L => realCovariance r (fun w => P.positionPropagator c0 L 0 0 w) (Y L)) atTop
      (𝓝 (realCovariance r (fun w => shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w))
        Y₀)) := by
  have hv : ∀ v, Tendsto (fun L => Y L v) atTop (𝓝 (Y₀ v)) := fun v =>
    ((continuous_apply v).tendsto Y₀).comp hY
  refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun p' => ?_
  unfold realCovariance
  split_ifs
  · exact P.tendsto_positionPropagator_zero c0 hc _ ((hv _).sub (hv _))
  · exact tendsto_const_nhds

theorem continuous_rootedPos (r : ℕ) : Continuous fun y : Fin r → ℝ × ℝ => rootedPos y := by
  refine continuous_pi fun v => ?_
  refine Fin.cases ?_ (fun k => ?_) v
  · simp only [rootedPos, Fin.cons_zero]; exact continuous_const
  · simp only [rootedPos, Fin.cons_succ]; exact continuous_apply k

theorem tendsto_pairFactor {r : ℕ} (w : ℤˣ) {p : ℝ → ℝ × ℝ} (hp : Tendsto p atTop (𝓝 0))
    {Y : ℝ → Fin (r + 1) → ℝ × ℝ} {Y₀ : Fin (r + 1) → ℝ × ℝ} (hY : Tendsto Y atTop (𝓝 Y₀))
    (S : Finset (Fin (2 * (2 * (r + 1))))) :
    Tendsto (fun L => pairFactor r w (p L) (Y L) S) atTop (𝓝 (pairFactor r w 0 Y₀ S)) := by
  have hv : ∀ v, Tendsto (fun L => Y L v) atTop (𝓝 (Y₀ v)) := fun v =>
    ((continuous_apply v).tendsto Y₀).comp hY
  have hph : ∀ a b, Tendsto (fun L => phaseExp (p L) (Y L a - Y L b)) atTop
      (𝓝 (phaseExp 0 (Y₀ a - Y₀ b))) := fun a b =>
    (continuous_phaseExp.tendsto ((0 : ℝ × ℝ), Y₀ a - Y₀ b)).comp
      (hp.prodMk_nhds ((hv a).sub (hv b)))
  unfold pairFactor
  split_ifs
  · exact ((tendsto_const_nhds.mul (hph _ _)).sub (tendsto_const_nhds.mul (hph _ _)))
  · exact tendsto_const_nhds

/-- **Continuous convergence of the rooted two-point integrand** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_pairIntegrand (hc : 0 < c0) (r : ℕ) (w : ℤˣ) {p : ℝ → ℝ × ℝ}
    (hp : Tendsto p atTop (𝓝 0)) {q : ℝ → Fin r → ℝ × ℝ} {u : Fin r → ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 u)) :
    Tendsto (fun L => pairIntegrand r w (fun w => P.positionPropagator c0 L 0 0 w) (p L) (q L))
      atTop (𝓝 (pairIntegrand r w
        (fun w => shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)) 0 u)) := by
  have hY : Tendsto (fun L => rootedPos (q L)) atTop (𝓝 (rootedPos u)) :=
    ((continuous_rootedPos r).tendsto u).comp hq
  have hC := P.tendsto_realCovariance c0 hc hY
  unfold pairIntegrand
  refine tendsto_finsetSum _ fun S _ => ?_
  exact (((continuous_coord_formalCumulant r S).tendsto _).comp hC).mul
    (tendsto_pairFactor w hp hY S)

end GMT20Parameters

end TiltedIsing.Impl.Reference
