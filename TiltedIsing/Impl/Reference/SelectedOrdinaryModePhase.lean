-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant

/-! # Mode phases in the finite native Wick recursion -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private noncomputable def phasedModeGen {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) :
    Gen m →ₗ[ℂ] Gen m :=
  (Pi.basisFun ℂ (Fin (4*m))).constr ℂ fun i =>
    let a := (fieldEquiv m).symm i
    (if a.2.2 then phase a.2.1 else 1) •
      Pi.single (fieldIndex (a.1,e a.2.1,a.2.2)) 1

private theorem phasedModeGen_single {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (b : Bool) (a : Fin m) (p : Bool) :
    phasedModeGen e phase (Pi.single (fieldIndex (b,a,p)) 1) =
      (if p then phase a else 1) • Pi.single (fieldIndex (b,e a,p)) 1 := by
  rw [single_eq_basisFun, phasedModeGen, Module.Basis.constr_basis]
  rw [show (fieldEquiv m).symm (fieldIndex (b,a,p)) = (b,a,p)
    from (fieldEquiv m).symm_apply_apply (b,a,p)]

/-- Relabel both blocks by the same permutation and multiply each plus field by its mode phase. -/
noncomputable def phasedModeMap {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) : Alg m →ₐ[ℂ] Alg m :=
  ExteriorAlgebra.map (phasedModeGen e phase)

private theorem phasedModeMap_gen {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (b : Bool) (a : Fin m) (p : Bool) :
    phasedModeMap e phase (gen (fieldIndex (b,a,p))) =
      (if p then phase a else 1) • gen (fieldIndex (b,e a,p)) := by
  change ExteriorAlgebra.map (phasedModeGen e phase) (ExteriorAlgebra.ι ℂ _) = _
  rw [ExteriorAlgebra.map_apply_ι, phasedModeGen_single, map_smul]
  rfl

/-- The signed relabelling of a slow field. -/
theorem phasedModeMap_phi {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) (a : Fin m) (p : Bool) :
    phasedModeMap e phase (phi p a) = (if p then phase a else 1) • phi p (e a) :=
  phasedModeMap_gen e phase false a p

private theorem phasedModeMap_basis {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (S : Finset (Fin (4*m))) :
    ∃ c : ℂ, phasedModeMap e phase (basis m S) = c • basis m (S.map (signedModeIndex e).toEmbedding) := by
  let T := S.map (signedModeIndex e).toEmbedding
  have hT : T.card = S.card := Finset.card_map _
  let t := T.orderIsoOfFin hT
  let q : Fin S.card → Fin (4*m) := fun i => signedModeIndex e (S.orderEmbOfFin rfl i)
  have hq : ∀ i, q i ∈ T := fun i =>
    Finset.mem_map.mpr ⟨_, S.orderEmbOfFin_mem rfl i, rfl⟩
  let f : Fin S.card → Fin S.card := fun i => t.symm ⟨q i,hq i⟩
  have hf : Function.Injective f := fun i j h =>
    (S.orderEmbOfFin rfl).injective ((signedModeIndex e).injective
      (congrArg Subtype.val (t.symm.injective h)))
  let π : Equiv.Perm (Fin S.card) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let a (i : Fin (4*m)) : ℂ := if ((fieldEquiv m).symm i).2.2 then phase ((fieldEquiv m).symm i).2.1 else 1
  have hmap (i : Fin (4*m)) :
      phasedModeGen e phase (Pi.single i 1) = a i • Pi.single (signedModeIndex e i) 1 := by
    obtain ⟨x,hx⟩ := (fieldEquiv m).surjective i
    rcases x with ⟨b,j,p⟩
    subst i
    change phasedModeGen e phase (Pi.single (fieldIndex (b,j,p)) 1) = _
    rw [phasedModeGen_single, show fieldIndex (b,e j,p) =
      signedModeIndex e (fieldEquiv m (b,j,p)) from (signedModeIndex_fieldIndex e b j p).symm]
    simp only [a, Equiv.symm_apply_apply]
  have hqπ (i : Fin S.card) : q i = T.orderEmbOfFin hT (π i) := by
    change q i = (t (t.symm ⟨q i,hq i⟩)).val
    rw [OrderIso.apply_symm_apply]
  refine ⟨(∏ i : Fin S.card, a (S.orderEmbOfFin rfl i)) * ((π.sign : ℤ) : ℂ), ?_⟩
  unfold phasedModeMap
  rw [map_basis_eq_ιMulti]
  simp only [hmap, AlternatingMap.map_smul_univ]
  have he : (fun i => (Pi.single (q i) 1 : Gen m)) =
      (fun i => (Pi.single (T.orderEmbOfFin hT i) 1 : Gen m)) ∘ π := by
    funext i
    rw [Function.comp_apply, hqπ]
  change (_ : ℂ) • ExteriorAlgebra.ιMulti ℂ S.card (fun i => Pi.single (q i) 1) = _
  rw [he, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
    ← basis_eq_ιMulti hT (T.orderEmbOfFin hT).strictMono (fun i => T.orderEmbOfFin_mem hT i),
    smul_smul]

/-- The coefficient of a slow pair is multiplied by the phase on its plus field. -/
theorem phasedModeMap_pairCoeff {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) (a : Fin m)
    (V : Alg m) : GMT20Parameters.pairCoeff (phasedModeMap e phase V) (e a) =
      phase a * GMT20Parameters.pairCoeff V a := by
  classical
  let S : Finset (Fin (4*m)) := {phiIdx a false, phiIdx a true}
  let T : Finset (Fin (4*m)) := {phiIdx (e a) false, phiIdx (e a) true}
  have hST : S.map (signedModeIndex e).toEmbedding = T := by
    simp only [S, T, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
    rw [show phiIdx a false = fieldIndex (false,a,false) from rfl,
      show phiIdx a true = fieldIndex (false,a,true) from rfl,
      signedModeIndex_fieldIndex, signedModeIndex_fieldIndex]
    rfl
  have hS : phasedModeMap e phase (basis m S) = phase a • basis m T := by
    rw [show basis m S = phi false a * phi true a from basis_pair (phiIdx_false_lt_true a),
      map_mul, phasedModeMap_phi, phasedModeMap_phi]
    simp only [Bool.false_eq_true, ite_false, ite_true, one_smul, Algebra.mul_smul_comm, phi]
    rw [← basis_pair (phiIdx_false_lt_true (e a))]
  have hlin : ((basis m).coord T).comp (phasedModeMap e phase).toLinearMap =
      phase a • ((basis m).coord S) := by
    apply (basis m).ext
    intro U
    by_cases h : U = S
    · subst U
      simp [hS, Module.Basis.coord_apply]
    · obtain ⟨c,hc⟩ := phasedModeMap_basis e phase U
      have hu : U.map (signedModeIndex e).toEmbedding ≠ T := fun he =>
        h (Finset.map_injective _ (he.trans hST.symm))
      simp [hc, Ne.symm hu, Ne.symm h, Module.Basis.coord_apply]
  simpa only [GMT20Parameters.pairCoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_neg, Module.Basis.coord_apply] using
    congrArg Neg.neg (LinearMap.congr_fun hlin V)

/-- Mode relabelling with phases commutes with degree-dependent field division. -/
theorem phasedModeMap_rescaleEven {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) (c : ℂ)
    (V : Alg m) : phasedModeMap e phase (rescaleEven c V) = rescaleEven c (phasedModeMap e phase V) := by
  change ((phasedModeMap e phase).toLinearMap.comp (rescaleEven c)) V =
    ((rescaleEven c).comp (phasedModeMap e phase).toLinearMap) V
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  obtain ⟨a,ha⟩ := phasedModeMap_basis e phase S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rescaleEven, Module.Basis.constr_basis,
    map_smul, ha, Finset.card_map]
  rw [smul_comm]

private theorem phasedModeMap_scalarPart {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) (V : Alg m) :
    scalarPart (phasedModeMap e phase V) = scalarPart V := by
  change (scalarPart.comp (phasedModeMap e phase).toLinearMap) V = scalarPart V
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  by_cases hs : S = ∅
  · subst S
    rw [basis_empty]
    simp
  · obtain ⟨a,ha⟩ := phasedModeMap_basis e phase S
    simp [ha, hs, scalarPart, Module.Basis.coord_apply]

/-- The same phase on both blocks commutes with replacing the slow field by the sum of fields. -/
theorem phasedModeMap_substitute {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) (V : Alg m) :
    phasedModeMap e phase (substitute V) = substitute (phasedModeMap e phase V) := by
  unfold phasedModeMap substitute
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  apply congrArg (fun f : Gen m →ₗ[ℂ] Gen m => ExteriorAlgebra.map f V)
  apply (Pi.basisFun ℂ (Fin (4*m))).ext
  intro i
  rw [← single_eq_basisFun]
  have hshiftφ (a : Fin m) (p : Bool) :
      shiftGen (Pi.single (phiIdx a p) 1) =
        Pi.single (phiIdx a p) 1 + Pi.single (xiIdx a p) 1 := by
    rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis]
    have ha : (phiIdx a p).val < 2*m := by
      change 2*a.val + (if p then 1 else 0) < 2*m
      split_ifs <;> omega
    rw [dite_eq_left ha]
    congr 2
    · exact Subsingleton.elim _ _
    · apply Fin.ext
      change 2*a.val + (if p then 1 else 0) + 2*m = 2*m+2*a.val+(if p then 1 else 0)
      omega
  have hshiftξ (a : Fin m) (p : Bool) :
      shiftGen (Pi.single (xiIdx a p) 1) = 0 := by
    rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis, dite_eq_right]
    change ¬ 2*m+2*a.val+(if p then 1 else 0) < 2*m
    omega
  have hφ (a : Fin m) (p : Bool) :
      phasedModeGen e phase (Pi.single (phiIdx a p) 1) =
        (if p then phase a else 1) • Pi.single (phiIdx (e a) p) 1 :=
    phasedModeGen_single e phase false a p
  have hξ (a : Fin m) (p : Bool) :
      phasedModeGen e phase (Pi.single (xiIdx a p) 1) =
        (if p then phase a else 1) • Pi.single (xiIdx (e a) p) 1 :=
    phasedModeGen_single e phase true a p
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
  · simp only [LinearMap.comp_apply, hshiftφ, hφ, hξ, map_add, map_smul, smul_add]
  · simp only [LinearMap.comp_apply, hshiftξ, hξ, map_zero, map_smul, smul_zero]

/-- The Wick step commutes with the mode action when the covariance compensates the plus phase. -/
theorem phasedModeMap_partialWick {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (g : Fin m → ℂ) (hg : ∀ i, phase i * g (e i) = g i) (V : Alg m) :
    phasedModeMap e phase (partialWick g V) = partialWick g (phasedModeMap e phase V) := by
  classical
  let B (i j : Fin m) : ℂ := if j = e i then 1 else 0
  let W (i j : Fin m) : ℂ := if j = e i then phase i else 0
  let f := firstStepGaussianLinearGeneratorMap B W
  let t := phiGen.comp ((phasedModeGen e phase).comp phiEmbedGen)
  have hcov : (Matrix.of fun i j => ∑ a, ∑ b, B i a * (Matrix.diagonal g) a b * W j b) =
      Matrix.diagonal g := by
    ext i j
    simp only [Matrix.of_apply, B, W, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : i = j
    · subst j
      simp [mul_comm, hg]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (fun h' => h (e.injective h'))]
  have hξ (a : Fin m) (p : Bool) :
      phasedModeGen e phase (Pi.single (xiIdx a p) 1) =
        (if p then phase a else 1) • Pi.single (xiIdx (e a) p) 1 :=
    phasedModeGen_single e phase true a p
  have hφ (a : Fin m) (p : Bool) :
      phasedModeGen e phase (Pi.single (phiIdx a p) 1) =
        (if p then phase a else 1) • Pi.single (phiIdx (e a) p) 1 :=
    phasedModeGen_single e phase false a p
  have hp (a : Fin m) (p : Bool) : (phiIdx a p).val < 2*m := by
    change 2*a.val+(if p then 1 else 0) < 2*m
    split_ifs <;> omega
  have hx (a : Fin m) (p : Bool) : 2*m ≤ (xiIdx a p).val := by
    change 2*m+2*a.val+(if p then 1 else 0) ≥ 2*m
    omega
  have hb (a : Fin m) : f (blackVector a) = blackVector (e a) := by
    simp [f, B]
  have hw (a : Fin m) : f (whiteVector a) = phase a • whiteVector (e a) := by
    simp [f, W]
  have hsplit :
      (xiGen.prod phiGen).comp (phasedModeGen e phase) =
        (f.prodMap t).comp (xiGen.prod phiGen) := by
    apply (Pi.basisFun ℂ (Fin (4*m))).ext
    intro i
    rw [← single_eq_basisFun]
    obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
    · simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_def, LinearMap.prodMap_apply,
        hφ, map_smul, xiGen_single, phiGen_single, xiPart_of_lt (hp _ _), map_zero, t, Prod.smul_mk, smul_zero,
        phiEmbedGen_phiPart (hp _ _)]
    · cases p <;>
        simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_def, LinearMap.prodMap_apply,
          hξ, xiGen_single, phiGen_single, phiPart_of_le (hx _ _), map_zero,
          xiPart_xiIdx_false, xiPart_xiIdx_true, Bool.false_eq_true, ite_true, ite_false, one_smul,
          map_smul, Prod.smul_mk, smul_zero, hb, hw]
  have hembed : (phasedModeGen e phase).comp phiEmbedGen = phiEmbedGen.comp t := by
    apply (Pi.basisFun ℂ (Fin (2*m))).ext
    intro j
    have hi : j.val < 4*m := by omega
    let i : Fin (4*m) := ⟨j.val,hi⟩
    have hpi : i.val < 2*m := j.isLt
    have hj : (Pi.basisFun ℂ (Fin (2*m))) j = phiPart i := by
      simp [phiPart, hpi, i]
    obtain ⟨a,p,he⟩ | ⟨a,p,he⟩ := phi_or_xi i
    · simp only [hj, LinearMap.comp_apply, t, he, hφ,
        map_smul, phiGen_single, phiEmbedGen_phiPart (hp _ _)]
    · exfalso
      rw [he] at hpi
      exact (not_lt_of_ge (hx _ _)) hpi
  have hs : splitAlg (phasedModeMap e phase V) =
      ExteriorAlgebra.map (f.prodMap t) (splitAlg V) := by
    unfold phasedModeMap splitAlg
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsplit,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hs]
  rw [externalCovarianceFunctional_colourLinear_naturality, hcov]
  unfold phasedModeMap phiEmbed
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hembed,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- The normalized logarithm commutes with mode relabelling and phases. -/
theorem phasedModeMap_logNormalized {m : ℕ} (e : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) (V : Alg m) :
    phasedModeMap e phase (logNormalized V) = logNormalized (phasedModeMap e phase V) := by
  simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, phasedModeMap_scalarPart]

end TiltedIsing.Impl.Reference.Packet7R1
