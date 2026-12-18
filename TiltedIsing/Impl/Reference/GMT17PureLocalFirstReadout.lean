-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalRootedBound
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# The readouts of the first effective potential as connected series

Clause (i) of the construction lemma at the first step: the local values of
`V^{(1)} = pureLocalPotential c0 t 1` are read from the external coordinates of `V^{(1)}`
(`twoPointKernel`, `quarticKernel` of `GMT17PureLocalBeta`). By the connected expansion
(GMT17 (6.52), A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1406.7710) every such coordinate
is the series `Σ_n (n!)⁻¹ coord_T κ_n` of the first-step cumulants; with the readout weight
`L^{2|T|-2}` its terms are bounded by `e² ρⁿ` uniformly in the volume (the rooted cluster bound of
`GMT17PureLocalRootedBound`). Hence the readouts are bounded uniformly in `L`, and they converge as
`L → ∞` as soon as every order converges (Tannery's theorem, dominated convergence for series).

## Statement

* `TwoBlock.coord_phiEmbed` (PROVEN): the external coordinate of `T ⊆ Fin (2m)` in the external
 algebra is the coordinate of `T` (embedded in the `φ` block) of the two-block algebra.
* `coord_pureLocalPotential_one_eq_tsum` (PROVEN, premise the cluster bound at this volume): for
 nonempty `T`, `coord_{T}(V^{(1)}) = Σ' n (n!)⁻¹ coord_T κ_n`.
* `norm_firstReadoutTerm_le` (PROVEN, premise `0 < c₀`): one `D ≥ 0` with
 `‖L^{2|T|-2} (n!)⁻¹ coord_T κ_n‖ ≤ e² (|t| A_{|T|}⁴ max 1 (8De²))ⁿ` for all `L ≥ 1`, `t`, `n`, `T`.
* `weighted_coord_pureLocalPotential_one` (PROVEN, premise `0 < c₀`): one `ε > 0` such that for
 `|t| < ε`, `L ≥ 1` and nonempty `T`, the weighted coordinate is the series of the weighted terms.
* `tendsto_of_tsum_termwise` (PROVEN, general): Tannery's theorem in the form used here.
* `twoPointKernel_pureLocalPotential_one_eq`, `quarticKernel_pureLocalPotential_one_eq` (PROVEN):
 the two readout kernels are, up to sign, weighted coordinates with `|T| = 2` and `|T| = 4`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace TwoBlock

variable {m : ℕ}

/-- The order embedding of the external generators into the `φ` block. -/
def phiEmb (m : ℕ) : Fin (2 * m) ↪ Fin (4 * m) := Fin.castLEEmb (by omega)

theorem phiEmb_val (i : Fin (2 * m)) : (phiEmb m i).val = i.val := rfl

theorem phiEmb_strictMono : StrictMono (phiEmb m) := fun _ _ h => h

/-- The ordered external monomial along its own enumeration. -/
theorem monomialBasis_eq_ιMulti_self (T : Finset (Fin (2 * m))) :
    monomialBasis m T = ExteriorAlgebra.ιMulti ℂ T.card
      (fun k => (Pi.single (T.orderEmbOfFin rfl k) 1 : GeneratorSpace m)) := by
  change (Pi.basisFun ℂ (Fin (2 * m))).ExteriorAlgebra T = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * m))) rfl,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti ℂ T.card (Pi.basisFun ℂ (Fin (2 * m)) ∘ T.orderEmbOfFin rfl) = _
  congr 1
  funext k
  simp only [Function.comp_apply, Pi.basisFun_apply]

theorem phiEmbedGen_single (i : Fin (2 * m)) :
    phiEmbedGen (Pi.single i 1 : GeneratorSpace m) = (Pi.single (phiEmb m i) 1 : Gen m) := by
  rw [show (Pi.single i (1 : ℂ) : GeneratorSpace m) = Pi.basisFun ℂ (Fin (2 * m)) i from
    (Pi.basisFun_apply ℂ (Fin (2 * m)) i).symm, phiEmbedGen, Module.Basis.constr_basis]
  rfl

/-- `phiEmbed` sends the external monomial of `T` to the two-block monomial of `T`. -/
theorem phiEmbed_monomialBasis (T : Finset (Fin (2 * m))) :
    phiEmbed (monomialBasis m T) = basis m (T.map (phiEmb m)) := by
  rw [monomialBasis_eq_ιMulti_self, phiEmbed, ExteriorAlgebra.map_apply_ιMulti,
    basis_eq_ιMulti (S := T.map (phiEmb m)) (n := T.card) (Finset.card_map _)
      (f := fun k => phiEmb m (T.orderEmbOfFin rfl k))
      (phiEmb_strictMono.comp (T.orderEmbOfFin rfl).strictMono)
      (fun k => Finset.mem_map_of_mem _ (T.orderEmbOfFin_mem rfl k))]
  congr 1
  funext k
  exact phiEmbedGen_single _

/-- **External coordinates are two-block coordinates** (PROVEN). -/
theorem coord_phiEmbed (y : Grassmann.Algebra m) (T : Finset (Fin (2 * m))) :
    (basis m).coord (T.map (phiEmb m)) (phiEmbed y) = (monomialBasis m).coord T y := by
  classical
  conv_lhs => rw [← (monomialBasis m).sum_repr y]
  rw [map_sum, map_sum]
  simp only [map_smul, phiEmbed_monomialBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
    smul_eq_mul, Finsupp.single_apply, Finset.map_inj, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem coord_basis (U V : Finset (Fin (4 * m))) :
    (basis m).coord U (basis m V) = if V = U then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The coordinates of the summed logarithmic coefficients. -/
theorem coord_stepLogSum (g : Fin m → ℂ) (X : Alg m) (U : Finset (Fin (4 * m))) :
    (basis m).coord U (stepLogSum g X) = ∑' n, (basis m).coord U (stepLogCoefficient g X n) := by
  classical
  rw [stepLogSum, map_sum]
  simp only [map_smul, coord_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- Scalars have no nonempty coordinates. -/
theorem coord_algebraMap_of_nonempty {U : Finset (Fin (4 * m))} (hU : U.Nonempty) (c : ℂ) :
    (basis m).coord U (algebraMap ℂ (Alg m) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← basis_empty, coord_basis,
    ite_eq_right (fun h => hU.ne_empty h.symm), smul_zero]

end TwoBlock

namespace GMT20Parameters

open TwoBlock

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The first-step cumulant of order `n` at volume `L`. -/
noncomputable def firstCumulant (t : ℝ) (L : ℝ) (n : ℕ) : Grassmann.Algebra (irDim c0 L) :=
  gaussianCovarianceJointCumulant (Matrix.diagonal (P.pureLocalStepCovariance c0 t 0 L))
    (fun _ : Fin n => splitAlg (P.pureLocalStepExponent c0 t 0 L))

/-- **The first effective potential as a connected series** (PROVEN, premise the cluster bound at
this volume): every nonempty external coordinate of `V^{(1)}` is `Σ' n (n!)⁻¹ coord_T κ_n`. -/
theorem coord_pureLocalPotential_one_eq_tsum {t L : ℝ} (hb : P.PureLocalCumulantBound c0 t 0 L)
    (T : Finset (Fin (2 * irDim c0 L))) (hT : T.Nonempty) :
    (basis _).coord (T.map (phiEmb _)) (P.pureLocalPotential c0 t 1 L) =
      ∑' n, ((n.factorial : ℂ)⁻¹) * (monomialBasis _).coord T (P.firstCumulant c0 t L n) := by
  have hV : scalarPart (P.pureLocalPotential c0 t 0 L) = 0 := map_zero _
  obtain ⟨-, hrep⟩ := P.pureLocalPotential_succ_eq_connected_of_summable c0 hV
    (P.summable_coord_pureLocalStepLogCoefficient_of_cumulantBound c0 hb)
  rw [show P.pureLocalPotential c0 t 1 L = P.pureLocalPotential c0 t (0 + 1) L from rfl, hrep,
    map_sub, coord_algebraMap_of_nonempty (hT.map), sub_zero, coord_stepLogSum]
  congr 1
  funext n
  rw [stepLogCoefficient_eq_cumulant, coord_phiEmbed, map_smul, smul_eq_mul]
  rfl

/-- The weighted readout term of order `n`: `L^{2|T|-2} (n!)⁻¹ coord_T κ_n`. -/
noncomputable def firstReadoutTerm (t L : ℝ) (T : Finset (Fin (2 * irDim c0 L))) (n : ℕ) : ℂ :=
  ((L : ℂ) ^ 2) ^ T.card / (L : ℂ) ^ 2 *
    (((n.factorial : ℂ)⁻¹) * (monomialBasis _).coord T (P.firstCumulant c0 t L n))

/-- **The rooted bound of the readout terms** (PROVEN, premise `0 < c₀`). -/
theorem norm_firstReadoutTerm_le (hc : 0 < c0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t L : ℝ), 1 ≤ L → ∀ (T : Finset (Fin (2 * irDim c0 L))) (n : ℕ),
      ‖P.firstReadoutTerm c0 t L T n‖ ≤
        Real.exp 2 * (|t| * P.rootedLegConst c0 T.card ^ 4 * max 1 (8 * D * Real.exp 2)) ^ n := by
  obtain ⟨D, hD0, hD⟩ := P.rooted_coord_cumulant_zero_le c0 hc
  refine ⟨D, hD0, fun t L hL T n => ?_⟩
  have hLpos : 0 < L := by linarith
  set A := P.rootedLegConst c0 T.card
  have hA : 0 ≤ A := P.rootedLegConst_nonneg c0 _
  set M := max 1 (8 * D * Real.exp 2)
  have hM : 1 ≤ M := le_max_left _ _
  have h8 : 0 ≤ 8 * D * Real.exp 2 := by positivity
  cases n with
  | zero =>
    have h0 : P.firstCumulant c0 t L 0 = 0 := by
      simp [firstCumulant, gaussianCovarianceJointCumulant, gaussianJointCumulant]
    rw [firstReadoutTerm, h0, map_zero, mul_zero, mul_zero, norm_zero]
    positivity
  | succ r =>
    have hb := hD t L hL r T
    have hnorm : ‖P.firstReadoutTerm c0 t L T (r + 1)‖ =
        (L ^ 2) ^ T.card / L ^ 2 * (((r + 1).factorial : ℝ)⁻¹ *
          ‖(monomialBasis _).coord T (P.firstCumulant c0 t L (r + 1))‖) := by
      rw [firstReadoutTerm, norm_mul, norm_mul, norm_div, norm_inv, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos, Complex.norm_natCast]
    rw [hnorm]
    have hf : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfp : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hL2 : 0 < L ^ 2 := by positivity
    calc (L ^ 2) ^ T.card / L ^ 2 * (((r + 1).factorial : ℝ)⁻¹ *
          ‖(monomialBasis _).coord T (P.firstCumulant c0 t L (r + 1))‖)
        = (((r + 1).factorial : ℝ)⁻¹ / L ^ 2) *
            (‖(monomialBasis _).coord T (P.firstCumulant c0 t L (r + 1))‖ * (L ^ 2) ^ T.card) := by
          ring
      _ ≤ (((r + 1).factorial : ℝ)⁻¹ / L ^ 2) *
            (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)) *
              (|t| * A ^ 4) ^ (r + 1)) := by
          exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = Real.exp 2 * (8 * D * Real.exp 2) ^ r * (|t| * A ^ 4) ^ (r + 1) / (r + 1) := by
          rw [hf]; field_simp
      _ ≤ Real.exp 2 * (8 * D * Real.exp 2) ^ r * (|t| * A ^ 4) ^ (r + 1) := by
          apply div_le_self (by positivity)
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          linarith
      _ ≤ Real.exp 2 * M ^ (r + 1) * (|t| * A ^ 4) ^ (r + 1) := by
          gcongr
          exact (pow_le_pow_left₀ h8 (le_max_right _ _) r).trans
            (pow_le_pow_right₀ hM (Nat.le_succ r))
      _ = Real.exp 2 * (|t| * A ^ 4 * M) ^ (r + 1) := by ring

/-- **The weighted coordinates of `V^{(1)}` as series of the readout terms** (PROVEN, premise
`0 < c₀`): one `ε > 0` such that for `|t| < ε`, `L ≥ 1` and nonempty `T`,
`L^{2|T|-2} coord_T V^{(1)} = Σ' n firstReadoutTerm n`. -/
theorem weighted_coord_pureLocalPotential_one (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ L : ℝ, 1 ≤ L → ∀ (T : Finset (Fin (2 * irDim c0 L))),
      T.Nonempty → ((L : ℂ) ^ 2) ^ T.card / (L : ℂ) ^ 2 *
          (basis _).coord (T.map (phiEmb _)) (P.pureLocalPotential c0 t 1 L) =
        ∑' n, P.firstReadoutTerm c0 t L T n := by
  obtain ⟨ε, hε, hb⟩ := P.pureLocalCumulantBound_zero c0 hc
  refine ⟨ε, hε, fun t ht L hL T hT => ?_⟩
  rw [P.coord_pureLocalPotential_one_eq_tsum c0 (hb t ht L hL) T hT, ← tsum_mul_left]
  rfl

/-- **Tannery's theorem in the form used for the readouts** (PROVEN). -/
theorem tendsto_of_tsum_termwise {F : ℕ → ℝ → ℂ} {R : ℝ → ℂ} {K ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1) (hrep : ∀ᶠ L in atTop, R L = ∑' n, F n L)
    (hbound : ∀ᶠ L in atTop, ∀ n, ‖F n L‖ ≤ K * ρ ^ n)
    (hlim : ∀ n, ∃ a, Tendsto (F n) atTop (𝓝 a)) : ∃ a, Tendsto R atTop (𝓝 a) := by
  choose a ha using hlim
  refine ⟨∑' n, a n, ?_⟩
  have h := tendsto_tsum_of_dominated_convergence (f := fun L n => F n L) (g := a)
    (bound := fun n => K * ρ ^ n) ((summable_geometric_of_lt_one hρ0 hρ).mul_left K) ha hbound
  exact h.congr' (hrep.mono fun L hL => hL.symm)

/-! ### The two readout kernels -/

/-- The external index `⟨φ^∓_a⟩` in `Fin (2m)`. -/
def phiIdx' {m : ℕ} (a : Fin m) (plus : Bool) : Fin (2 * m) :=
  ⟨2 * a.val + (if plus then 1 else 0), by have := a.isLt; split_ifs <;> omega⟩

theorem phiEmb_phiIdx' {m : ℕ} (a : Fin m) (plus : Bool) :
    phiEmb m (phiIdx' a plus) = phiIdx a plus := Fin.ext rfl

/-- The external pair `{φ^-_a, φ^+_a}`. -/
def pairSet {m : ℕ} (a : Fin m) : Finset (Fin (2 * m)) := {phiIdx' a false, phiIdx' a true}

theorem pairSet_card {m : ℕ} (a : Fin m) : (pairSet a).card = 2 := by
  rw [pairSet, Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  simp [phiIdx'] at this

theorem pairSet_map {m : ℕ} (a : Fin m) :
    (pairSet a).map (phiEmb m) = {phiIdx a false, phiIdx a true} := by
  simp [pairSet, phiEmb_phiIdx']

theorem pairSet_nonempty {m : ℕ} (a : Fin m) : (pairSet a).Nonempty := by
  simp [pairSet]

/-- **The two-point readout as a weighted coordinate** (PROVEN). -/
theorem twoPointKernel_eq_weighted {L : ℝ} (V : Alg (irDim c0 L)) {n : ℤ × ℤ}
    (hn : n ∈ irModes c0 L) (w : ℤˣ) :
    twoPointKernel c0 L V n w = -(((L : ℂ) ^ 2) ^ (pairSet (irEquiv c0 L (⟨n, hn⟩, w))).card /
      (L : ℂ) ^ 2 * (basis _).coord ((pairSet (irEquiv c0 L (⟨n, hn⟩, w))).map (phiEmb _)) V) := by
  classical
  by_cases hL : (L : ℂ) = 0
  · simp [twoPointKernel, hn, hL]
  rw [twoPointKernel, dite_eq_left hn, pairCoeff, pairSet_card, pairSet_map,
    Module.Basis.coord_apply]
  field_simp

/-- The external quartic `{φ^-_A, φ^+_A, φ^-_B, φ^+_B}`, `A = ((0,0),+)`, `B = ((0,0),-)`. -/
def quadSet {m : ℕ} (A B : Fin m) : Finset (Fin (2 * m)) :=
  {phiIdx' A false, phiIdx' A true, phiIdx' B false, phiIdx' B true}

theorem quadSet_map {m : ℕ} (A B : Fin m) :
    (quadSet A B).map (phiEmb m) = {phiIdx A false, phiIdx A true, phiIdx B false, phiIdx B true} := by
  simp [quadSet, phiEmb_phiIdx']

theorem quadSet_card {m : ℕ} {A B : Fin m} (hAB : A ≠ B) : (quadSet A B).card = 4 := by
  have hv : A.val ≠ B.val := fun h => hAB (Fin.ext h)
  rw [quadSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; have := congrArg Fin.val h; simp [phiIdx'] at this
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> simp [phiIdx'] at this <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> simp [phiIdx'] at this <;>
      omega

theorem quadSet_nonempty {m : ℕ} (A B : Fin m) : (quadSet A B).Nonempty := by
  simp [quadSet]

/-- **The quartic readout as a weighted coordinate** (PROVEN). -/
theorem quarticKernel_eq_weighted {L : ℝ} (V : Alg (irDim c0 L))
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) :
    quarticKernel c0 L V =
      ((L : ℂ) ^ 2) ^ (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
          (irEquiv c0 L (⟨(0, 0), h0⟩, -1))).card / (L : ℂ) ^ 2 *
        (basis _).coord ((quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
          (irEquiv c0 L (⟨(0, 0), h0⟩, -1))).map (phiEmb _)) V := by
  classical
  have hAB : irEquiv c0 L (⟨(0, 0), h0⟩, 1) ≠ irEquiv c0 L (⟨(0, 0), h0⟩, -1) := by
    intro h
    have h1 := congrArg (fun x => ((x.2 : ℤˣ) : ℤ)) ((irEquiv c0 L).injective h)
    norm_num at h1
  by_cases hL : (L : ℂ) = 0
  · simp [quarticKernel, h0, hL]
  rw [quarticKernel, dite_eq_left h0, quadSet_card hAB, quadSet_map, Module.Basis.coord_apply]
  field_simp

end GMT20Parameters

end TiltedIsing.Impl.Reference
