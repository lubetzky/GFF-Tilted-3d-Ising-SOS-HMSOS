-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceUnitSource
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import Mathlib.Tactic

/-! # Independent chirality charges on the finite S5 source history

The constant rephasings of §5.7.1 [`sec:sharp-source-flow`] commute with Wick integration,
ordinary quadratic subtraction, and the square-zero source logarithm.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private noncomputable def chargeWeight {m : ℕ} (u : Fin m → ℂ) (i : Fin (4 * m)) : ℂ :=
  let k : Fin m := if h : i.val < 2 * m then ⟨i.val / 2, by omega⟩
    else ⟨(i.val - 2 * m) / 2, by have := i.isLt; omega⟩
  if i.val % 2 = 1 then u k else (u k)⁻¹

private theorem inPhi {m : ℕ} (i : Fin m) (p : Bool) : InPhiBlock (phiIdx i p) := by
  have := i.isLt
  cases p <;> simp only [InPhiBlock, phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem notInPhi {m : ℕ} (i : Fin m) (p : Bool) : ¬ InPhiBlock (xiIdx i p) := by
  cases p <;> simp only [InPhiBlock, xiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem chargeWeight_phi {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (p : Bool) :
    chargeWeight u (phiIdx i p) = if p then u i else (u i)⁻¹ := by
  unfold chargeWeight
  have hi : (phiIdx i p).val < 2 * m := inPhi i p
  rw [dite_eq_left hi]
  have hk : (⟨(phiIdx i p).val / 2, by omega⟩ : Fin m) = i := by
    apply Fin.ext
    cases p
    · simp [phiIdx]
    · change (2 * i.val + 1) / 2 = i.val
      omega
  have hp : (phiIdx i p).val % 2 = 1 ↔ p = true := by
    cases p <;> simp [phiIdx]
  simp only [hk, hp]

private theorem chargeWeight_xi {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (p : Bool) :
    chargeWeight u (xiIdx i p) = if p then u i else (u i)⁻¹ := by
  unfold chargeWeight
  have hi : ¬ (xiIdx i p).val < 2 * m := notInPhi i p
  rw [dite_eq_right hi]
  have hk : (⟨((xiIdx i p).val - 2 * m) / 2, by have := (xiIdx i p).isLt; omega⟩ : Fin m) = i := by
    apply Fin.ext
    cases p
    · simp [xiIdx]
    · change (2 * m + 2 * i.val + 1 - 2 * m) / 2 = i.val
      omega
  have hp : (xiIdx i p).val % 2 = 1 ↔ p = true := by
    cases p <;> simp [xiIdx, Nat.add_mod]
  simp only [hk, hp]

private theorem gen_cases {m : ℕ} (i : Fin (4 * m)) :
    (∃ a p, i = phiIdx a p) ∨ ∃ a p, i = xiIdx a p := by
  by_cases h : InPhiBlock i
  · left
    change i.val < 2 * m at h
    refine ⟨⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1), Fin.ext ?_⟩
    by_cases hp : i.val % 2 = 1 <;> simp [phiIdx, hp] <;> omega
  · right
    change ¬ i.val < 2 * m at h
    have := i.isLt
    refine ⟨⟨(i.val - 2 * m) / 2, by omega⟩, decide (i.val % 2 = 1), Fin.ext ?_⟩
    by_cases hp : i.val % 2 = 1 <;> simp [xiIdx, hp] <;> omega

private theorem charge_substitute {m : ℕ} (u : Fin m → ℂ) (X : Alg m) :
    torus (chargeWeight u) (substitute X) = substitute (torus (chargeWeight u) X) := by
  have h : (torus (chargeWeight u)).comp substitute =
      substitute.comp (torus (chargeWeight u)) := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℂ (Fin (4*m))).ext
    intro i
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change torus (chargeWeight u) (substitute (gen i)) =
      substitute (torus (chargeWeight u) (gen i))
    rcases gen_cases i with ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩
    · have hs : substitute (gen (phiIdx a p)) = gen (phiIdx a p) + gen (xiIdx a p) := by
        simp only [gen, substitute, ExteriorAlgebra.map_apply_ι, shiftGen_phiIdx, map_add]
      simp only [hs, map_add, torus_gen, map_smul, smul_add, chargeWeight_phi, chargeWeight_xi]
    · have hs : substitute (gen (xiIdx a p)) = 0 := by
        have hi : ¬ (xiIdx a p).val < 2 * m := notInPhi a p
        simp only [gen, substitute, ExteriorAlgebra.map_apply_ι, ← Pi.basisFun_apply, shiftGen,
          Module.Basis.constr_basis, dite_eq_right hi, map_zero]
      rw [hs, map_zero, torus_gen, map_smul, hs, smul_zero]
  exact AlgHom.congr_fun h X

private theorem charge_internal_product {m : ℕ} (u : Fin m → ℂ) (hu : ∀ a, u a ≠ 0)
    {S : Finset (Fin (4*m))} (hS : XiPairClosed S) :
    ∏ i ∈ S.filter (fun i => ¬ InPhiBlock i), chargeWeight u i = 1 := by
  let pair (a : Fin m) : Finset (Fin (4*m)) := {xiIdx a false, xiIdx a true}
  have he : S.filter (fun i => ¬ InPhiBlock i) = (xiPairs S).biUnion pair := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hi, hb⟩
      rcases gen_cases i with ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩
      · exact (hb (inPhi a p)).elim
      refine ⟨a, ?_, ?_⟩
      · cases p
        · simp [xiPairs, hi]
        · simp [xiPairs, (hS a).mpr hi]
      · cases p <;> simp [pair]
    · rintro ⟨a, ha, hi⟩
      have ha' : xiIdx a false ∈ S := (Finset.mem_filter.mp ha).2
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨ha', notInPhi a false⟩
      · exact ⟨(hS a).mp ha', notInPhi a true⟩
  have hd : Set.PairwiseDisjoint (↑(xiPairs S) : Set (Fin m)) pair := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro i ha hb
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;>
      exact hab (xiIdx_inj.mp h).1
  rw [he, Finset.prod_biUnion hd]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [show pair a = insert (xiIdx a false) {xiIdx a true} from rfl,
    Finset.prod_insert (by simp [(xiIdx_false_lt_true a).ne]), Finset.prod_singleton,
    chargeWeight_xi, chargeWeight_xi]
  simp only [Bool.false_eq_true, ite_false, ite_true, inv_mul_cancel₀ (hu a)]

private theorem charge_partialWick {m : ℕ} (u : Fin m → ℂ) (hu : ∀ a, u a ≠ 0)
    (cov : Fin m → ℂ) (X : Alg m) :
    torus (chargeWeight u) (partialWick cov X) = partialWick cov (torus (chargeWeight u) X) := by
  change ((torus (chargeWeight u)).toLinearMap.comp (partialWick cov)) X =
    ((partialWick cov).comp (torus (chargeWeight u)).toLinearMap) X
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, torus_basis,
    partialWick, Module.Basis.constr_basis, map_smul]
  split_ifs with h
  · have hprod := Finset.prod_filter_mul_prod_filter_not S InPhiBlock (chargeWeight u)
    rw [charge_internal_product u hu h, mul_one] at hprod
    rw [map_smul, torus_basis, hprod, smul_smul, smul_smul]
    exact congrArg (· • basis m (S.filter InPhiBlock)) (mul_comm _ _)
  · rw [map_zero, smul_zero]

private theorem charge_rescale {m : ℕ} (u : Fin m → ℂ) (z : ℂ) (X : Alg m) :
    torus (chargeWeight u) (rescaleEven z X) = rescaleEven z (torus (chargeWeight u) X) := by
  change ((torus (chargeWeight u)).toLinearMap.comp (rescaleEven z)) X =
    ((rescaleEven z).comp (torus (chargeWeight u)).toLinearMap) X
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, torus_basis, rescaleEven,
    Module.Basis.constr_basis, map_smul, smul_smul, mul_comm]

private theorem charge_scalar {m : ℕ} (u : Fin m → ℂ) (X : Alg m) :
    scalarPart (torus (chargeWeight u) X) = scalarPart X := by
  simpa only [scalarPart, Module.Basis.coord_apply, Finset.prod_empty, one_mul] using
    repr_torus (chargeWeight u) X ∅

private noncomputable def chargePair {m : ℕ} (u : Fin m → ℂ) (c : ℂ) :
    O4OneSource m →ₐ[ℂ] O4OneSource m where
  toFun x := (torus (chargeWeight u) x.fst, c • torus (chargeWeight u) x.snd)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change c • torus (chargeWeight u) (x.snd + y.snd) =
        c • torus (chargeWeight u) x.snd + c • torus (chargeWeight u) y.snd
      rw [map_add, smul_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change c • torus (chargeWeight u) (x.fst * y.snd + x.snd * y.fst) =
        torus (chargeWeight u) x.fst * (c • torus (chargeWeight u) y.snd) +
          (c • torus (chargeWeight u) x.snd) * torus (chargeWeight u) y.fst
      rw [map_add, map_mul, map_mul, smul_add, mul_smul_comm, smul_mul_assoc]
  commutes' t := TrivSqZeroExt.ext ((torus (chargeWeight u)).commutes t) (by
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    simp)

private theorem charge_integrate {m : ℕ} (u : Fin m → ℂ) (hu : ∀ a, u a ≠ 0)
    (c : ℂ) (cov : Fin m → ℂ) (X : O4OneSource m) :
    chargePair u c (o4IntegrateOneSource cov X) =
      o4IntegrateOneSource cov (chargePair u c X) := by
  let s : O4OneSource m → O4OneSource m := fun x => (substitute x.fst, substitute x.snd)
  let W : O4OneSource m → O4OneSource m := fun x =>
    ∑ k ∈ Finset.range (4*m+2), ((k.factorial : ℂ)⁻¹) • (s x) ^ k
  have hs : chargePair u c (s X) = s (chargePair u c X) := by
    apply TrivSqZeroExt.ext
    · exact charge_substitute u X.fst
    · change c • torus (chargeWeight u) (substitute X.snd) =
        substitute (c • torus (chargeWeight u) X.snd)
      rw [charge_substitute, map_smul]
  have hW : chargePair u c (W X) = W (chargePair u c X) := by
    simp only [W, map_sum, map_smul, map_pow, hs]
  change chargePair u c (partialWick cov (W X).fst, partialWick cov (W X).snd) =
    (partialWick cov (W (chargePair u c X)).fst, partialWick cov (W (chargePair u c X)).snd)
  rw [← hW]
  apply TrivSqZeroExt.ext
  · exact charge_partialWick u hu cov _
  · change c • torus (chargeWeight u) (partialWick cov (W X).snd) =
      partialWick cov (c • torus (chargeWeight u) (W X).snd)
    rw [charge_partialWick u hu, map_smul]

private theorem charge_log {m : ℕ} (u : Fin m → ℂ) (c : ℂ) (X : O4OneSource m) :
    chargePair u c (o4LogNormalizedOneSource X) =
      o4LogNormalizedOneSource (chargePair u c X) := by
  let normW : O4OneSource m → O4OneSource m := fun x =>
    let s := scalarPart x.fst
    let ds := scalarPart x.snd
    (s⁻¹ • x.fst - 1, s⁻¹ • x.snd - (ds * s⁻¹ ^ 2) • x.fst)
  have hn : chargePair u c (normW X) = normW (chargePair u c X) := by
    apply TrivSqZeroExt.ext
    · change torus (chargeWeight u) ((scalarPart X.fst)⁻¹ • X.fst - 1) =
        (scalarPart (torus (chargeWeight u) X.fst))⁻¹ • torus (chargeWeight u) X.fst - 1
      rw [charge_scalar, map_sub, map_smul, map_one]
    · let T := torus (chargeWeight u)
      let s := scalarPart X.fst
      let ds := scalarPart X.snd
      change c • T (s⁻¹ • X.snd - (ds * s⁻¹ ^ 2) • X.fst) =
        (scalarPart (T X.fst))⁻¹ • (c • T X.snd) -
          (scalarPart (c • T X.snd) * (scalarPart (T X.fst))⁻¹ ^ 2) • T X.fst
      rw [show scalarPart (T X.fst) = s from charge_scalar u _,
        show scalarPart (c • T X.snd) = c * ds by
          rw [map_smul]; exact congrArg (c * ·) (charge_scalar u _)]
      simp only [map_sub, map_smul, smul_sub, smul_smul, mul_comm s⁻¹ c, mul_assoc]
  change chargePair u c
      (∑ k ∈ Finset.range (4*m+2), ((-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)) • (normW X)^(k+1)) =
    ∑ k ∈ Finset.range (4*m+2), ((-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)) •
      (normW (chargePair u c X))^(k+1)
  simp only [map_sum, map_smul, map_pow, hn]

private noncomputable def chiralityWeight (w : ℤˣ) : ℂ := if w = 1 then 2 else 1

private theorem chiralityWeight_ne_zero (w : ℤˣ) : chiralityWeight w ≠ 0 := by
  unfold chiralityWeight
  split <;> norm_num

private noncomputable def modeWeight (b L : ℝ) (i : Fin (irDim b L)) : ℂ :=
  chiralityWeight ((irEquiv b L).symm i).2

private noncomputable def sourceCharge (a : O4SourceLabel) : ℂ :=
  chiralityWeight a.1 * (chiralityWeight a.2)⁻¹

private theorem charge_phiMode (b L : ℝ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    torus (chargeWeight (modeWeight b L)) (phiMode b L p n w) =
      (if p then chiralityWeight w else (chiralityWeight w)⁻¹) • phiMode b L p n w := by
  unfold phiMode
  split
  · simp only [phi, torus_gen, chargeWeight_phi, modeWeight, Equiv.symm_apply_apply]
  · rw [map_zero, smul_zero]

private theorem charge_vertex (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ) :
    torus (chargeWeight (modeWeight (o4UVRadius D N) L)) (o4GaussianVertex D g N L) =
      o4GaussianVertex D g N L := by
  have hm : chiralityWeight (-1) = 1 := by norm_num [chiralityWeight]
  simp only [o4GaussianVertex, map_smul, map_sum, map_mul, charge_phiMode,
    Bool.false_eq_true, ite_true, ite_false, smul_mul_smul_comm,
    mul_inv_cancel₀ (chiralityWeight_ne_zero _), hm, inv_one, one_smul]

private theorem charge_quadratic (b L : ℝ) (ν : ℤˣ → ℂ) (d : ℤˣ → ℂ × ℂ) :
    torus (chargeWeight (modeWeight b L)) (localQuadratic b L ν d) = localQuadratic b L ν d := by
  simp only [localQuadratic, map_smul, map_sum, map_mul, charge_phiMode,
    Bool.false_eq_true, ite_true, ite_false, smul_mul_smul_comm,
    mul_inv_cancel₀ (chiralityWeight_ne_zero _), one_smul]

private theorem charge_unitBilinear (b L : ℝ) (a : O4SourceLabel) :
    torus (chargeWeight (modeWeight b L)) (o4UnitBilinear b L a) =
      sourceCharge a • o4UnitBilinear b L a := by
  simp only [o4UnitBilinear, map_smul, map_sum, map_mul, charge_phiMode, Bool.false_eq_true,
    ite_true, ite_false, smul_mul_smul_comm, ← Finset.smul_sum]
  exact smul_comm _ (sourceCharge a) _

private theorem charge_weight_fixed (D : AdaptedInfraredCutoffData) (g : ℝ)
    (N : ℕ) (a : O4SourceLabel) (j : ℕ) (L : ℝ) :
    chargePair (modeWeight (o4UVRadius D N) L) (sourceCharge a)⁻¹
      (o4GaussianSourceWeight D g N a j L) = o4GaussianSourceWeight D g N a j L := by
  let b := o4UVRadius D N
  let u := modeWeight b L
  let c := (sourceCharge a)⁻¹
  have hu (i : Fin (irDim b L)) : u i ≠ 0 := chiralityWeight_ne_zero _
  have ha : sourceCharge a ≠ 0 :=
    mul_ne_zero (chiralityWeight_ne_zero _) (inv_ne_zero (chiralityWeight_ne_zero _))
  change chargePair u c (o4GaussianSourceWeight D g N a j L) =
    o4GaussianSourceWeight D g N a j L
  induction j with
  | zero =>
    let X : O4OneSource (irDim b L) :=
      TrivSqZeroExt.inl (o4GaussianVertex D g N L) + TrivSqZeroExt.inr (o4UnitBilinear b L a)
    have hX : chargePair u c X = X := by
      apply TrivSqZeroExt.ext
      · change torus (chargeWeight u) (o4GaussianVertex D g N L + 0) =
          o4GaussianVertex D g N L + 0
        rw [add_zero, charge_vertex]
      · change c • torus (chargeWeight u) (0 + o4UnitBilinear b L a) =
          0 + o4UnitBilinear b L a
        rw [zero_add, charge_unitBilinear, smul_smul, inv_mul_cancel₀ ha, one_smul]
    unfold o4GaussianSourceWeight
    rw [charge_integrate u hu, hX]
  | succ j ih =>
    let V := o4LogNormalizedOneSource (o4GaussianSourceWeight D g N a j L)
    have hV : chargePair u c V = V := by
      dsimp only [V]
      rw [charge_log, ih]
    have hfst : torus (chargeWeight u) V.fst = V.fst := congrArg TrivSqZeroExt.fst hV
    have hsnd : c • torus (chargeWeight u) V.snd = V.snd := congrArg TrivSqZeroExt.snd hV
    let jets := o4GaussianJets D g N j
    let z := if j = 0 then 0 else (gmt20MatchingParameters D).scalarRatio jets
    let U := rescaleEven (1 + z)⁻¹ (V.fst - localQuadratic b L jets.nu jets.grad)
    let R := rescaleEven (1 + z)⁻¹ V.snd
    let X : O4OneSource (irDim b L) :=
      if j = 0 then V else TrivSqZeroExt.inl U + TrivSqZeroExt.inr R
    have hX : chargePair u c X = X := by
      by_cases hj : j = 0
      · simpa only [X, ite_eq_left hj] using hV
      · simp only [X, ite_eq_right hj]
        apply TrivSqZeroExt.ext
        · change torus (chargeWeight u) (U + 0) = U + 0
          rw [add_zero]
          dsimp only [U]
          rw [charge_rescale, map_sub, hfst, charge_quadratic]
        · change c • torus (chargeWeight u) (0 + R) = 0 + R
          rw [zero_add]
          dsimp only [R]
          rw [charge_rescale, ← map_smul, hsnd]
    change chargePair u c (o4IntegrateOneSource
      ((gmt20MatchingParameters D).shellCovariance b L (N+j) z) X) = _
    rw [charge_integrate u hu, hX]
    rw [o4GaussianSourceWeight]

private theorem sourceCharge_eq_iff (a a' : O4SourceLabel) :
    sourceCharge a = sourceCharge a' ↔ a = a' ∨ (a.1 = a.2 ∧ a'.1 = a'.2) := by
  rcases a with ⟨a₁, a₂⟩
  rcases a' with ⟨a₁', a₂'⟩
  rcases Int.units_eq_one_or a₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or a₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or a₁' with rfl | rfl <;>
    rcases Int.units_eq_one_or a₂' with rfl | rfl <;>
    norm_num [sourceCharge, chiralityWeight]

/-- Independent chiral charges prohibit every mixed entry involving a
mass label at each finite period, cutoff and shell. The two density
labels have equal constant charge and require the adapted rotation. -/
theorem o4GaussianFiniteSourceJet_offDiag_of_mass (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (L : ℝ) {a a' : O4SourceLabel} (hne : a ≠ a')
    (hm : a.1 ≠ a.2 ∨ a'.1 ≠ a'.2) :
    o4GaussianFiniteSourceJet D g N j a a' L = 0 := by
  let b := o4UVRadius D N
  let u := modeWeight b L
  let c := sourceCharge a
  let V := o4GaussianSourcePotential D g N a j L
  have hc : c ≠ 0 :=
    mul_ne_zero (chiralityWeight_ne_zero _) (inv_ne_zero (chiralityWeight_ne_zero _))
  have hfix : c⁻¹ • torus (chargeWeight u) V = V := by
    change (chargePair u c⁻¹ (o4LogNormalizedOneSource
      (o4GaussianSourceWeight D g N a j L))).snd = V
    rw [charge_log, charge_weight_fixed]
    rfl
  have hV : torus (chargeWeight u) V = c • V := by
    calc
      _ = c • (c⁻¹ • torus (chargeWeight u) V) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = _ := congrArg (c • ·) hfix
  have hchar : sourceCharge a' - c ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    rcases (sourceCharge_eq_iff a a').mp h.symm with he | ⟨he, he'⟩
    · exact hne he
    · exact hm.elim (fun hn => hn he) (fun hn => hn he')
  have hread (n : ℤ × ℤ) : o4BilinearModeReadout b L V n a' = 0 := by
    classical
    unfold o4BilinearModeReadout
    split
    · rename_i hn
      let i := irEquiv b L (⟨n, hn⟩, a'.1)
      let k := irEquiv b L (⟨n, hn⟩, a'.2)
      have hd : phiIdx i true ≠ phiIdx k false := fun h => by
        simp only [phiIdx_inj, Bool.true_eq_false, and_false] at h
      let S : Finset (Fin (4 * irDim b L)) := {phiIdx i true, phiIdx k false}
      have hs : (∏ x ∈ S, chargeWeight u x) = sourceCharge a' := by
        rw [show S = insert (phiIdx i true) {phiIdx k false} from rfl,
          Finset.prod_insert (by simpa only [Finset.mem_singleton] using hd),
          Finset.prod_singleton, chargeWeight_phi, chargeWeight_phi]
        simp only [Bool.false_eq_true, ite_true, ite_false, u, modeWeight, i, k,
          Equiv.symm_apply_apply, sourceCharge]
      have h := repr_torus (chargeWeight u) V S
      rw [hs, hV, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
      have he : (sourceCharge a' - c) * (basis _).repr V S = 0 := by rw [sub_mul, ← h, sub_self]
      have hzero := (mul_eq_zero.mp he).resolve_left hchar
      change _ * (basis _).repr V S = 0
      rw [hzero, mul_zero]
    · rfl
  change (o4BilinearModeReadout b L V (0, 0) a' + o4BilinearModeReadout b L V (-1, 0) a' +
    o4BilinearModeReadout b L V (0, -1) a' + o4BilinearModeReadout b L V (-1, -1) a') / 4 = 0
  simp only [hread, add_zero, zero_div]

/-- A mixed density readout with opposite quarter-turn characters
vanishes on the S5 centered probe, whose four momenta form one orbit. -/
theorem o4GaussianFiniteSourceJet_eq_zero_of_quarterTurn (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N j : ℕ) (a a' : O4SourceLabel) (L : ℝ)
    (hR :
      let read := fun n => o4BilinearModeReadout (o4UVRadius D N) L
        (o4GaussianSourcePotential D g N a j L) n a'
      ∀ n : ℤ × ℤ, read (-n.2 - 1, n.1) = -read n) :
    o4GaussianFiniteSourceJet D g N j a a' L = 0 := by
  let read := fun n => o4BilinearModeReadout (o4UVRadius D N) L
    (o4GaussianSourcePotential D g N a j L) n a'
  have h₀ : read (-1, 0) = -read (0, 0) := by simpa only [neg_zero, zero_sub] using hR (0, 0)
  have h₁ : read (0, -1) = -read (-1, -1) := by
    simpa only [neg_neg, sub_self] using hR (-1, -1)
  change (read (0, 0) + read (-1, 0) + read (0, -1) + read (-1, -1)) / 4 = 0
  rw [h₀, h₁, add_neg_cancel, zero_add, neg_add_cancel, zero_div]

end TiltedIsing.Impl.RG
