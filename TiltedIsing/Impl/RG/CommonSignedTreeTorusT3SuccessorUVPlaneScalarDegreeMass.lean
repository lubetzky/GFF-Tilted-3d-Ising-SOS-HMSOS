-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneScalarHistoryMass
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The degree sum of the pinned plane scalar remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped ENNReal

private abbrev vacuumDegree (q : ℕ) : Fin 1 → ℕ := fun _ => q+q-2

private abbrev VacuumDegreeFibre (q : ℕ) :=
  {d : SourceRGVacuumColorDatum 1 // d.degree = vacuumDegree q}

private noncomputable def unaryVacuumPairs (d : SourceRGVacuumColorDatum 1) : ℕ :=
  firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack

private theorem unaryVacuum_degree_eq (d : SourceRGVacuumColorDatum 1) :
    d.degree 0 + 2 = unaryVacuumPairs d + unaryVacuumPairs d := by
  simpa only [Fin.sum_univ_one, unaryVacuumPairs] using d.sum_degree_eq

private theorem unaryVacuum_pairs_pos (d : SourceRGVacuumColorDatum 1) :
    0 < unaryVacuumPairs d := by
  have h := unaryVacuum_degree_eq d
  omega

private theorem vacuumDegreeFibre_card_le {q : ℕ} (hq : 0 < q) :
    Fintype.card (VacuumDegreeFibre q) ≤ 4^q := by
  have he : q+q-2+2 = q+q := by omega
  rw [← Nat.card_eq_fintype_card]
  simpa only [vacuumDegree, Fin.prod_univ_one, he, pow_add, ← mul_pow,
    show (2 : ℕ)*2 = 4 by decide] using sourceRGVacuumDegreeFiber_card_le (vacuumDegree q)

/-- The complete one-child, nonquartic scalar sum on the original
plane internal and vacuum windows is dominated by a series over pair
counts. The child allowance is measured before summing the nested
history values at each query and after dividing by its input factorial. -/
theorem PhysicalT3PlaneShellCutoff.scalarRows_unaryRemainder_absMass_le_of_degreeMass
    (F : PhysicalT3PlaneShellCutoff) {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {κ s Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (R : PhysicalT3PlaneCoefficientRows) (B : ℕ → ℝ≥0∞)
    (hB : ∀ (q : ℕ), 0 < q → q ≠ 2 → ∀ (i : Fin (q+q)), i.val = 0 →
      (∑' y : {u : Fin (q+q) → JetLeg × Pt // (u i).2 = 0},
        ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val)) *
          (R [] _ (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)).absMass) ≤
        (((q+q).factorial : ℕ) : ℝ≥0∞) * B q) :
    let W := {F with scalar := F.scalar.filter (fun d => d.1 = 0)}
    let N := {W with scalar := W.scalar.filter (fun d => d.2.degree 0 + 2 ≠ 4)}
    (N.scalarRows g R []).absMass ≤
      ∑' q : ℕ, if 0 < q ∧ q ≠ 2 then ENNReal.ofReal (4*Cg*s)^q * B q else 0 := by
  intro W N
  let Q : ℕ → Prop := fun q => 0 < q ∧ q ≠ 2
  let I := {a : Σ k : ℕ, SourceRGVacuumColorDatum (k+1) // a ∈ N.scalar}
  let arity (a : I) : a.val.1 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp a.property).1).2
  let d (a : I) : SourceRGVacuumColorDatum 1 :=
    cast (congrArg (fun k => SourceRGVacuumColorDatum (k+1)) (arity a)) a.val.2
  have hd (a : I) : d a ≍ a.val.2 := by
    have aux {k : ℕ} (v : SourceRGVacuumColorDatum (k+1)) (hk : k = 0) :
        cast (congrArg (fun j => SourceRGVacuumColorDatum (j+1)) hk) v ≍ v := by
      subst k
      rfl
    exact aux a.val.2 (arity a)
  have hnot (a : I) : (d a).degree 0 + 2 ≠ 4 := by
    rcases a with ⟨⟨k,v⟩,hv⟩
    have hk : k = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    subst k
    exact (Finset.mem_filter.mp hv).2
  have hrow (a : I) :
      (N.scalarDatumRows g a.val.2 R []).absMass = (N.scalarDatumRows g (d a) R []).absMass := by
    rcases a with ⟨⟨k,v⟩,hv⟩
    have hk : k = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    subst k
    rfl
  let q (a : I) := unaryVacuumPairs (d a)
  have hq (a : I) : Q (q a) := by
    refine ⟨unaryVacuum_pairs_pos _, ?_⟩
    intro he
    have hh : (d a).degree 0 + 2 = q a + q a := unaryVacuum_degree_eq (d a)
    exact hnot a (by omega)
  have hlen (a : I) : ((d a).family.words 0).length = q a+q a :=
    ((d a).length 0).trans (unaryVacuum_degree_eq (d a))
  let e (a : I) : Σ k : ℕ, VacuumDegreeFibre k :=
    ⟨q a, ⟨d a, funext fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have hh : (d a).degree 0 + 2 = q a + q a := unaryVacuum_degree_eq (d a)
      change (d a).degree 0 = q a + q a - 2
      omega⟩⟩
  have he : Function.Injective e := by
    intro a b hab
    have hab' : (a.val.2 : SourceRGVacuumColorDatum (a.val.1+1)) ≍ b.val.2 := by
      have hD := congrArg (fun x : Σ k : ℕ, VacuumDegreeFibre k => x.2.val) hab
      exact (hd a).symm.trans (hD.heq.trans (hd b))
    refine Subtype.ext (Sigma.ext ?_ hab')
    exact ((Finset.mem_filter.mp (Finset.mem_filter.mp a.property).1).2).trans
      ((Finset.mem_filter.mp (Finset.mem_filter.mp b.property).1).2).symm
  let mass (k : ℕ) := if Q k then ENNReal.ofReal (Cg*s)^k * B k else 0
  have hDatum (a : I) : (N.scalarDatumRows g a.val.2 R []).absMass ≤ mass (q a) := by
    rw [hrow a]
    change _ ≤ if Q (q a) then ENNReal.ofReal (Cg*s)^(q a) * B (q a) else 0
    rw [ite_eq_left (hq a)]
    have hPin (i : Fin ((d a).family.words 0).length) (hi : i.val = 0) :
        (∑' y : {u : Fin ((d a).family.words 0).length → JetLeg × Pt // (u i).2 = 0},
          ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val)) *
            (R [] _ (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)).absMass) ≤
          ((((d a).family.words 0).length.factorial : ℕ) : ℝ≥0∞) * B (q a) := by
      have transport {m n : ℕ} (hm : m = n)
          (h : ∀ i : Fin n, i.val = 0 →
            (∑' y : {u : Fin n → JetLeg × Pt // (u i).2 = 0},
              ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val)) *
                (R [] n (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)).absMass) ≤
              ((n.factorial : ℕ) : ℝ≥0∞) * B (q a)) (j : Fin m) (hj : j.val = 0) :
          (∑' y : {u : Fin m → JetLeg × Pt // (u j).2 = 0},
            ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val)) *
              (R [] m (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)).absMass) ≤
            ((m.factorial : ℕ) : ℝ≥0∞) * B (q a) := by
        subst n
        exact h j hj
      exact transport (hlen a) (hB (q a) (hq a).1 (hq a).2) i hi
    have h := N.scalarDatumRows_unary_absMass_le_of_pinnedChild g G (d a) R _ hPin
    refine h.trans_eq ?_
    change ENNReal.ofReal ((Cg*s)^(q a) / (((d a).family.words 0).length.factorial : ℝ)) *
      ((((d a).family.words 0).length.factorial : ℕ) * B (q a)) = _
    rw [← ENNReal.ofReal_pow (mul_nonneg G.gram_pos.le G.scale_pos.le), ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _)
        (by positivity)), div_mul_cancel₀ _ (by positivity)]
  rw [PhysicalT3PlaneShellCutoff.scalarRows, PhysicalT3PlaneRows.absMass_bind]
  change (∑ a : I, _) ≤ _
  calc
    _ ≤ ∑ a : I, mass (q a) := Finset.sum_le_sum fun a _ => hDatum a
    _ ≤ ∑' a : Σ k : ℕ, VacuumDegreeFibre k, mass a.1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional I)]
      exact ENNReal.tsum_comp_le_tsum_of_injective he (fun a => mass a.1)
    _ = ∑' k : ℕ, ∑ a : VacuumDegreeFibre k, mass k := by
      rw [ENNReal.tsum_sigma']
      simp only [tsum_fintype]
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : Q k
      · rw [show mass k = ENNReal.ofReal (Cg*s)^k * B k from ite_eq_left hk, ite_eq_left hk]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show 4*Cg*s = 4*(Cg*s) by ring, ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
          mul_pow, mul_assoc, show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num]
        exact mul_le_mul' (by exact_mod_cast vacuumDegreeFibre_card_le hk.1) le_rfl
      · simp only [mass, ite_eq_right hk, Finset.sum_const_zero]
        exact bot_le

/-- For a nonquartic one-child scalar sum, the original quadratic
sector is charged once. The even degrees from six upward start at
the cube of the upper Gram ratio. -/
theorem uvPlaneScalarRemainder_series_le_of_degreeReserve
    (g T B₂ B : ℝ≥0∞) (A : ℕ → ℝ≥0∞)
    (h₂ : A 1 ≤ B₂) (hA : ∀ k, 3 ≤ k → A k ≤ T^(k+k) * B) :
    (∑' k : ℕ, if 0 < k ∧ k ≠ 2 then g^k * A k else 0) ≤
      g * B₂ + ((g*T^2)^3 * (1-g*T^2)⁻¹) * B := by
  let f (k : ℕ) := if 0 < k ∧ k ≠ 2 then g^k * A k else 0
  change ∑' k, f k ≤ _
  rw [ENNReal.tsum_eq_add_tsum_ite 1]
  have h1 : f 1 ≤ g * B₂ := by
    dsimp only [f]
    rw [ite_eq_left (by decide : 0 < (1 : ℕ) ∧ (1 : ℕ) ≠ 2), pow_one]
    exact mul_le_mul' le_rfl h₂
  refine add_le_add h1 ?_
  let u := g*T^2
  have hRestricted :
      (∑' k : ℕ, @ite ℝ≥0∞ (k = 1) (Classical.propDecidable _) 0 (f k)) ≤
        ∑' k : ℕ, if 3 ≤ k then u^k * B else 0 := by
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk : 3 ≤ k
    · rw [ite_eq_right (by omega : k ≠ 1), ite_eq_left hk]
      simp only [f, ite_eq_left (show 0 < k ∧ k ≠ 2 by omega)]
      have hp : u^k = g^k * T^(k+k) := by
        dsimp only [u]
        rw [mul_pow, ← pow_mul, two_mul]
      rw [hp, mul_assoc]
      exact mul_le_mul' le_rfl (hA k hk)
    · rw [ite_eq_right hk]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> norm_num [f]
  refine hRestricted.trans_eq ?_
  let e : ℕ ≃ {k : ℕ // 3 ≤ k} :=
    { toFun := fun k => ⟨k+3, by omega⟩
      invFun := fun k => k.val-3
      left_inv := fun k => by simp
      right_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.property) }
  have hsub : (∑' k : {k : ℕ // 3 ≤ k}, u^k.val * B) =
      ∑' k : ℕ, if 3 ≤ k then u^k * B else 0 := by
    refine (tsum_subtype {k : ℕ | 3 ≤ k} (fun k => u^k * B)).trans ?_
    apply tsum_congr
    intro k
    by_cases hk : 3 ≤ k
    · rw [ite_eq_left hk, Set.indicator_of_mem (s := {k : ℕ | 3 ≤ k}) hk]
    · rw [ite_eq_right hk, Set.indicator_of_notMem (s := {k : ℕ | 3 ≤ k}) hk]
  refine hsub.symm.trans ((e.tsum_eq (fun k : {k : ℕ // 3 ≤ k} => u^k.val * B)).symm.trans ?_)
  change (∑' k : ℕ, u^(k+3) * B) = _
  simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  ac_rfl

/-- The one-pair prepared coefficient costs one factor of the shell
scale. The remaining nonquartic degrees spend at least three upper
Gram factors, uniformly in the finite windows. -/
theorem uvPlaneScalarRemainder_series_le_of_coldCaps
    {s U C J M : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hU : 0 ≤ U)
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (T : ℝ≥0∞) (A : ℕ → ℝ≥0∞)
    (h₂ : A 1 ≤ ENNReal.ofReal (J*s*U))
    (hA : ∀ k, 3 ≤ k → A k ≤ T^(k+k) * ENNReal.ofReal (M*U))
    {D : ℝ} (hD : 0 ≤ D) (hRatio : ENNReal.ofReal (C*s)*T^2 ≤ ENNReal.ofReal (D*s))
    (hSmall : D*s ≤ 1/2) :
    (∑' k : ℕ, if 0 < k ∧ k ≠ 2 then (ENNReal.ofReal (C*s))^k * A k else 0) ≤
      ENNReal.ofReal ((C*J + 2*D^3*M)*s^2*U) := by
  let u := ENNReal.ofReal (C*s)*T^2
  have hu : u ≤ ENNReal.ofReal (1/2) := hRatio.trans (ENNReal.ofReal_le_ofReal hSmall)
  have hden : ENNReal.ofReal (1/2) ≤ 1-u := by
    calc
      _ = 1-ENNReal.ofReal (1/2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
      _ ≤ _ := tsub_le_tsub_left hu _
  have hInv : (1-u)⁻¹ ≤ ENNReal.ofReal 2 := by
    calc
      _ ≤ (ENNReal.ofReal (1/2))⁻¹ := ENNReal.inv_le_inv.mpr hden
      _ = _ := by rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  refine (uvPlaneScalarRemainder_series_le_of_degreeReserve _ T _ _ A h₂ hA).trans ?_
  change ENNReal.ofReal (C*s) * ENNReal.ofReal (J*s*U) +
    (u^3*(1-u)⁻¹) * ENNReal.ofReal (M*U) ≤ _
  calc
    _ ≤ ENNReal.ofReal (C*s) * ENNReal.ofReal (J*s*U) +
        ((ENNReal.ofReal (D*s))^3 * ENNReal.ofReal 2) * ENNReal.ofReal (M*U) :=
      add_le_add le_rfl (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hRatio _) hInv) le_rfl)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow (mul_nonneg hD hs)]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : s^3 ≤ s^2 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (sq_nonneg s) hs₁
      calc
        _ = C*J*s^2*U + (2*D^3*M*U) * s^3 := by ring
        _ ≤ C*J*s^2*U + (2*D^3*M*U) * s^2 := by gcongr
        _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
