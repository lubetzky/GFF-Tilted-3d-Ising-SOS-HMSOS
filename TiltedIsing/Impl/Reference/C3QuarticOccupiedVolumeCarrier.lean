-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardOccupiedMass
public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # A common occupied indexing type for the period limit -/

public section

open Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The occupied degree, labelled word and positive coupling-order
index before restricting the degree to the finite exterior carrier. -/
abbrev Packet7C3UnboundedOccupiedVertex :=
  Σ f : {n : ℕ // 2 ≤ n}, (Fin f.val → Bool × Bool) × ℕ

/-- The bounded occupied carrier is exactly the degree restriction of
the volume-independent carrier. Each label and coupling order is kept. -/
def packet7C3OccupiedVertex_equivRestricted (D : ℕ) :
    Packet7C3OccupiedVertex D ≃ {x : Packet7C3UnboundedOccupiedVertex // x.1.val ≤ D} where
  toFun x := ⟨⟨⟨x.1.val.val,x.1.property⟩,x.2⟩, Nat.le_of_lt_succ x.1.val.isLt⟩
  invFun x := ⟨⟨⟨x.val.1.val,Nat.lt_succ_of_le x.property⟩,x.val.1.property⟩,x.val.2⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun x => by cases x; rfl

/-- Infinite sums of fixed-arity words on the finite exterior carrier
can be written on a common index type by extension by zero. -/
theorem packet7C3OccupiedVertex_tuple_tsum_eq (D n : ℕ)
    (F : (Fin n → Packet7C3OccupiedVertex D) → ℂ) :
    (∑' x, F x) = ∑' x : Fin n → Packet7C3UnboundedOccupiedVertex,
      if hx : ∀ i, (x i).1.val ≤ D then
        F (fun i => (packet7C3OccupiedVertex_equivRestricted D).symm ⟨x i,hx i⟩)
      else 0 := by
  classical
  let E : (Fin n → Packet7C3OccupiedVertex D) ≃
      {x : Fin n → Packet7C3UnboundedOccupiedVertex // ∀ i, (x i).1.val ≤ D} :=
    (Equiv.piCongrRight fun _ => packet7C3OccupiedVertex_equivRestricted D).trans
      { toFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
        invFun := fun x i => ⟨x.val i,x.property i⟩
        left_inv := fun x => by funext i; rfl
        right_inv := fun x => by cases x; rfl }
  let S : Set (Fin n → Packet7C3UnboundedOccupiedVertex) := {x | ∀ i, (x i).1.val ≤ D}
  let G (x : Fin n → Packet7C3UnboundedOccupiedVertex) := if hx : x ∈ S then F (E.symm ⟨x,hx⟩) else 0
  have hG : S.indicator G = G := by
    funext x
    by_cases hx : x ∈ S <;> simp [G,hx]
  calc
    _ = ∑' x : S, G x := by
      calc
        _ = ∑' x, G (E x) := tsum_congr fun x => by
          have hx : (E x).val ∈ S := (E x).property
          simp only [G, dite_eq_left hx, E.symm_apply_apply]
        _ = _ := E.tsum_eq (fun x : S => G x)
    _ = ∑' x, S.indicator G x := tsum_subtype S G
    _ = _ := by rw [hG]; rfl

/-- Every fixed finite collection of occupied degrees fits on the
actual infrared Fourier carrier at sufficiently large period. -/
theorem packet7C3_irDim_tendsto_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (irDim c) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  let mode (i : Fin n) : ℤ × ℤ := (i.val,0)
  have hNear (i : Fin n) :
      ∀ᶠ L : ℝ in atTop, planeNorm (adaptedMode L (mode i)) < c := by
    have h := continuous_planeNorm.continuousAt.tendsto.comp (tendsto_adaptedMode (mode i))
    have hZero : planeNorm (0 : ℝ × ℝ) = 0 := by simp [planeNorm]
    rw [hZero] at h
    exact h.eventually (Iio_mem_nhds hc)
  have hModes := Filter.eventually_all.mpr hNear
  filter_upwards [eventually_gt_atTop (0 : ℝ),hModes] with L hL hModesL
  let f (i : Fin n) : IRPair c L :=
    (⟨mode i, by
        by_contra hm
        exact (not_le_of_gt (hModesL i)) (le_planeNorm_of_not_mem_irModes hc hL hm)⟩,1)
  have hf : Function.Injective f := by
    intro i j hij
    have he : (i.val : ℤ) = j.val := congrArg (fun p : IRPair c L => p.1.val.1) hij
    exact Fin.ext (Int.ofNat.inj he)
  simpa only [irDim, Fintype.card_fin] using Fintype.card_le_of_injective f hf

private theorem occupiedVertex_tsum_geometric_lt_top
    (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (ha₁ : 4*a < 1) (hu₁ : u < 1) :
    (∑' x : Packet7C3UnboundedOccupiedVertex,
      ENNReal.ofReal (a ^ x.1.val * u ^ x.2.2)) < ⊤ := by
  classical
  let w (f : {n : ℕ // 2 ≤ n}) : ℝ≥0∞ := ENNReal.ofReal ((4*a)^f.val)
  let q := ∑' r : ℕ, (ENNReal.ofReal u)^r
  have hq : q < ⊤ :=
    tsum_geometric_lt_top.mpr (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hu₁)
  have ha' : ENNReal.ofReal (4*a) < 1 := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ha₁
  have hsum : (∑' f, w f) < ⊤ := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun f : ℕ => ENNReal.ofReal ((4*a)^f))).trans_lt ?_
    simp_rw [ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha)]
    exact tsum_geometric_lt_top.mpr ha'
  have hTerm (f : {n : ℕ // 2 ≤ n}) :
      (∑' (p : (Fin f.val → Bool × Bool) × ℕ), ENNReal.ofReal (a^f.val * u^p.2)) =
        w f * q := by
    have hCard : Fintype.card (Fin f.val → Bool × Bool) = 4^f.val := by
      norm_num [Fintype.card_fun, Fintype.card_prod]
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp_rw [ENNReal.ofReal_mul (pow_nonneg ha _), ENNReal.ofReal_pow hu,
      ENNReal.tsum_mul_left]
    change ∑ _ : Fin f.val → Bool × Bool, ENNReal.ofReal (a^f.val) * q = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard, Nat.cast_pow, ← mul_assoc]
    congr 1
    dsimp only [w]
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_pow ha]
    norm_num
  rw [ENNReal.tsum_sigma']
  simp only [hTerm, ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top hsum hq

/-- A common geometric degree and coupling-order reserve permits the
volume limit of the signed sum at fixed arity. All binary label words are
counted by their actual cardinality (4^f). -/
theorem packet7C3OccupiedVertex_tuple_tsum_tendsto_of_geometric
    {J : Type*} {l : Filter J} {n : ℕ}
    (a u C : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (hC : 0 ≤ C) (ha₁ : 4*a < 1) (hu₁ : u < 1)
    (F : J → (Fin n → Packet7C3UnboundedOccupiedVertex) → ℂ)
    (G : (Fin n → Packet7C3UnboundedOccupiedVertex) → ℂ)
    (hEach : ∀ x, Tendsto (fun L => F L x) l (𝓝 (G x)))
    (hDom : ∀ᶠ L in l, ∀ x, ‖F L x‖ ≤ C * ∏ i, a^(x i).1.val * u^(x i).2.2) :
    Tendsto (fun L => ∑' x, F L x) l (𝓝 (∑' x, G x)) := by
  let w (x : Packet7C3UnboundedOccupiedVertex) : ℝ := a^x.1.val * u^x.2.2
  have hw (x : Packet7C3UnboundedOccupiedVertex) : 0 ≤ w x :=
    mul_nonneg (pow_nonneg ha _) (pow_nonneg hu _)
  let bound (x : Fin n → Packet7C3UnboundedOccupiedVertex) : ℝ := C * ∏ i, w (x i)
  apply tendsto_tsum_of_dominated_convergence (bound := bound) ?_ hEach hDom
  apply summable_norm_iff.mp
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have hNorm (x : Fin n → Packet7C3UnboundedOccupiedVertex) :
      ‖bound x‖ₑ = ENNReal.ofReal C * ∏ i, ENNReal.ofReal (w (x i)) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hC (Finset.prod_nonneg fun i _ => hw (x i))),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_prod_of_nonneg (fun i _ => hw (x i))]
  simp_rw [hNorm]
  rw [ENNReal.tsum_mul_left, tsum_pi_product (fun (_ : Fin n) x => ENNReal.ofReal (w x))]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.prod_lt_top fun _ _ => occupiedVertex_tsum_geometric_lt_top a u ha hu ha₁ hu₁)).ne

/-- Spending a joint budget at the larger degree and coupling weights
leaves both geometric factors available at a fixed occupied vertex. -/
theorem packet7C3OccupiedVertex_activity_le_of_largerWeights
    {D : ℕ} (v : Packet7C3OccupiedVertex D → ℝ≥0∞)
    (A₀ A γ t : ℝ) (hA₀ : 0 < A₀) (hA : 0 ≤ A) (hγ : 0 < γ) (ht : 0 ≤ t)
    (B : ℝ≥0∞)
    (hMass : (∑' x, ENNReal.ofReal (A₀^x.1.val.val) *
      ENNReal.ofReal (γ^(x.2.2+1)) * v x) ≤ B)
    (x : Packet7C3OccupiedVertex D) :
    ENNReal.ofReal (A^x.1.val.val) * ENNReal.ofReal (t^(x.2.2+1)) * v x ≤
      B * ENNReal.ofReal ((A/A₀)^x.1.val.val * (t/γ)^(x.2.2+1)) := by
  have hA' : 0 ≤ A/A₀ := div_nonneg hA hA₀.le
  have ht' : 0 ≤ t/γ := div_nonneg ht hγ.le
  have hDegree : ENNReal.ofReal (A^x.1.val.val) =
      ENNReal.ofReal ((A/A₀)^x.1.val.val) * ENNReal.ofReal (A₀^x.1.val.val) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hA' _), ← mul_pow, div_mul_cancel₀ _ hA₀.ne']
  have hOrder : ENNReal.ofReal (t^(x.2.2+1)) =
      ENNReal.ofReal ((t/γ)^(x.2.2+1)) * ENNReal.ofReal (γ^(x.2.2+1)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg ht' _), ← mul_pow, div_mul_cancel₀ _ hγ.ne']
  rw [hDegree, hOrder, ENNReal.ofReal_mul (pow_nonneg hA' _)]
  refine (show _ = (ENNReal.ofReal (A₀^x.1.val.val) *
      ENNReal.ofReal (γ^(x.2.2+1)) * v x) *
        (ENNReal.ofReal ((A/A₀)^x.1.val.val) * ENNReal.ofReal ((t/γ)^(x.2.2+1))) by ac_rfl).le.trans ?_
  exact mul_le_mul' ((ENNReal.le_tsum (f := fun x : Packet7C3OccupiedVertex D =>
    ENNReal.ofReal (A₀^x.1.val.val) * ENNReal.ofReal (γ^(x.2.2+1)) * v x) x).trans hMass) le_rfl

end TiltedIsing.Impl.Reference
