-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import all TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # Central inversion of the finite reference model

Central momentum inversion and a minus sign on the plus fields preserve the
quartic interaction and the odd relativistic covariance. The four-corner
quadratic value changes sign under this transformation.
-/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock Filter Topology TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem phi_or_xi {m : ℕ} (i : Fin (4*m)) :
    (∃ a p, i = phiIdx a p) ∨ (∃ a p, i = xiIdx a p) := by
  by_cases h : i.val < 2*m
  · let a : Fin m := ⟨i.val / 2, by omega⟩
    apply Or.inl
    by_cases hp : i.val % 2 = 1
    · refine ⟨a,true,Fin.ext ?_⟩
      change i.val = 2*(i.val/2)+1
      omega
    · refine ⟨a,false,Fin.ext ?_⟩
      change i.val = 2*(i.val/2)+0
      omega
  · let a : Fin m := ⟨xiLabel i, xiLabel_lt i⟩
    rcases eq_xiIdx_of_xiLabel (by omega) a rfl with he | he
    · exact Or.inr ⟨a,false,he⟩
    · exact Or.inr ⟨a,true,he⟩

private def fieldIndex {m : ℕ} (a : Bool × Fin m × Bool) : Fin (4*m) :=
  if a.1 then xiIdx a.2.1 a.2.2 else phiIdx a.2.1 a.2.2

private theorem fieldIndex_bijective (m : ℕ) :
    Function.Bijective (@fieldIndex m) := by
  constructor
  · rintro ⟨b,a,p⟩ ⟨b',a',p'⟩ h
    cases b <;> cases b' <;> simp only [fieldIndex, Bool.false_eq_true,
      ite_false, ite_true] at h
    · obtain ⟨rfl,rfl⟩ := phiIdx_inj.mp h
      rfl
    · have he := congrArg Fin.val h
      change 2*a.val + (if p then 1 else 0) =
        2*m + 2*a'.val + (if p' then 1 else 0) at he
      split_ifs at he <;> omega
    · have he := congrArg Fin.val h
      change 2*m + 2*a.val + (if p then 1 else 0) =
        2*a'.val + (if p' then 1 else 0) at he
      split_ifs at he <;> omega
    · obtain ⟨rfl,rfl⟩ := xiIdx_inj.mp h
      rfl
  · intro i
    obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
    · exact ⟨(false,a,p),rfl⟩
    · exact ⟨(true,a,p),rfl⟩

private noncomputable def fieldEquiv (m : ℕ) : (Bool × Fin m × Bool) ≃ Fin (4*m) :=
  Equiv.ofBijective fieldIndex (fieldIndex_bijective m)

private noncomputable def signedModeGen {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Gen m →ₗ[ℂ] Gen m :=
  (Pi.basisFun ℂ (Fin (4*m))).constr ℂ fun i =>
    let a := (fieldEquiv m).symm i
    (if a.2.2 then (-1 : ℂ) else 1) •
      Pi.single (fieldIndex (a.1,e a.2.1,a.2.2)) 1

private theorem signedModeGen_single {m : ℕ} (e : Equiv.Perm (Fin m))
    (b : Bool) (a : Fin m) (p : Bool) :
    signedModeGen e (Pi.single (fieldIndex (b,a,p)) 1) =
      (if p then (-1 : ℂ) else 1) • Pi.single (fieldIndex (b,e a,p)) 1 := by
  rw [single_eq_basisFun, signedModeGen, Module.Basis.constr_basis]
  rw [show (fieldEquiv m).symm (fieldIndex (b,a,p)) = (b,a,p)
    from (fieldEquiv m).symm_apply_apply (b,a,p)]

/-- Relabel both blocks by the same mode permutation and negate the plus fields. -/
noncomputable def signedModeMap {m : ℕ} (e : Equiv.Perm (Fin m)) : Alg m →ₐ[ℂ] Alg m :=
  ExteriorAlgebra.map (signedModeGen e)

private theorem signedModeMap_gen {m : ℕ} (e : Equiv.Perm (Fin m))
    (b : Bool) (a : Fin m) (p : Bool) :
    signedModeMap e (gen (fieldIndex (b,a,p))) =
      (if p then (-1 : ℂ) else 1) • gen (fieldIndex (b,e a,p)) := by
  change ExteriorAlgebra.map (signedModeGen e) (ExteriorAlgebra.ι ℂ _) = _
  rw [ExteriorAlgebra.map_apply_ι, signedModeGen_single, map_smul]
  rfl

/-- The signed relabelling of a slow field. -/
theorem signedModeMap_phi {m : ℕ} (e : Equiv.Perm (Fin m)) (a : Fin m) (p : Bool) :
    signedModeMap e (phi p a) = (if p then (-1 : ℂ) else 1) • phi p (e a) :=
  signedModeMap_gen e false a p

private noncomputable def signedModeIndex {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (4*m)) :=
  (fieldEquiv m).symm.trans
    ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr e (Equiv.refl Bool))).trans (fieldEquiv m))

private theorem signedModeIndex_fieldIndex {m : ℕ} (e : Equiv.Perm (Fin m))
    (b : Bool) (a : Fin m) (p : Bool) :
    signedModeIndex e (fieldIndex (b,a,p)) = fieldIndex (b,e a,p) := by
  change signedModeIndex e (fieldEquiv m (b,a,p)) = _
  simp [signedModeIndex, fieldEquiv]

private theorem signedModeMap_basis {m : ℕ} (e : Equiv.Perm (Fin m))
    (S : Finset (Fin (4*m))) :
    ∃ c : ℂ, signedModeMap e (basis m S) = c • basis m (S.map (signedModeIndex e).toEmbedding) := by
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
  let a (i : Fin (4*m)) : ℂ := if ((fieldEquiv m).symm i).2.2 then -1 else 1
  have hmap (i : Fin (4*m)) :
      signedModeGen e (Pi.single i 1) = a i • Pi.single (signedModeIndex e i) 1 := by
    obtain ⟨x,hx⟩ := (fieldEquiv m).surjective i
    rcases x with ⟨b,j,p⟩
    subst i
    change signedModeGen e (Pi.single (fieldIndex (b,j,p)) 1) = _
    rw [signedModeGen_single, show fieldIndex (b,e j,p) =
      signedModeIndex e (fieldEquiv m (b,j,p)) from (signedModeIndex_fieldIndex e b j p).symm]
    simp only [a, Equiv.symm_apply_apply]
  have hqπ (i : Fin S.card) : q i = T.orderEmbOfFin hT (π i) := by
    change q i = (t (t.symm ⟨q i,hq i⟩)).val
    rw [OrderIso.apply_symm_apply]
  refine ⟨(∏ i : Fin S.card, a (S.orderEmbOfFin rfl i)) * ((π.sign : ℤ) : ℂ), ?_⟩
  unfold signedModeMap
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

private theorem signedModeMap_pairCoeff {m : ℕ} (e : Equiv.Perm (Fin m)) (a : Fin m)
    (V : Alg m) : GMT20Parameters.pairCoeff (signedModeMap e V) (e a) =
      -GMT20Parameters.pairCoeff V a := by
  classical
  let S : Finset (Fin (4*m)) := {phiIdx a false, phiIdx a true}
  let T : Finset (Fin (4*m)) := {phiIdx (e a) false, phiIdx (e a) true}
  have hST : S.map (signedModeIndex e).toEmbedding = T := by
    simp only [S, T, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
    rw [show phiIdx a false = fieldIndex (false,a,false) from rfl,
      show phiIdx a true = fieldIndex (false,a,true) from rfl,
      signedModeIndex_fieldIndex, signedModeIndex_fieldIndex]
    rfl
  have hS : signedModeMap e (basis m S) = -basis m T := by
    rw [show basis m S = phi false a * phi true a from basis_pair (phiIdx_false_lt_true a),
      map_mul, signedModeMap_phi, signedModeMap_phi]
    simp only [Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul, mul_neg, phi]
    rw [← basis_pair (phiIdx_false_lt_true (e a))]
  have hlin : ((basis m).coord T).comp (signedModeMap e).toLinearMap =
      -((basis m).coord S) := by
    apply (basis m).ext
    intro U
    by_cases h : U = S
    · subst U
      simp [hS, Module.Basis.coord_apply]
    · obtain ⟨c,hc⟩ := signedModeMap_basis e U
      have hu : U.map (signedModeIndex e).toEmbedding ≠ T := fun he =>
        h (Finset.map_injective _ (he.trans hST.symm))
      simp [hc, Ne.symm hu, Ne.symm h, Module.Basis.coord_apply]
  exact congrArg Neg.neg (LinearMap.congr_fun hlin V)

private theorem signedModeMap_rescaleEven {m : ℕ} (e : Equiv.Perm (Fin m)) (c : ℂ)
    (V : Alg m) : signedModeMap e (rescaleEven c V) = rescaleEven c (signedModeMap e V) := by
  change ((signedModeMap e).toLinearMap.comp (rescaleEven c)) V =
    ((rescaleEven c).comp (signedModeMap e).toLinearMap) V
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  obtain ⟨a,ha⟩ := signedModeMap_basis e S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rescaleEven, Module.Basis.constr_basis,
    map_smul, ha, Finset.card_map]
  rw [smul_comm]

private theorem signedModeMap_scalarPart {m : ℕ} (e : Equiv.Perm (Fin m)) (V : Alg m) :
    scalarPart (signedModeMap e V) = scalarPart V := by
  change (scalarPart.comp (signedModeMap e).toLinearMap) V = scalarPart V
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  by_cases hs : S = ∅
  · subst S
    rw [basis_empty]
    simp
  · obtain ⟨a,ha⟩ := signedModeMap_basis e S
    simp [ha, hs, scalarPart, Module.Basis.coord_apply]

private theorem signedModeMap_substitute {m : ℕ} (e : Equiv.Perm (Fin m)) (V : Alg m) :
    signedModeMap e (substitute V) = substitute (signedModeMap e V) := by
  unfold signedModeMap substitute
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
      signedModeGen e (Pi.single (phiIdx a p) 1) =
        (if p then (-1 : ℂ) else 1) • Pi.single (phiIdx (e a) p) 1 :=
    signedModeGen_single e false a p
  have hξ (a : Fin m) (p : Bool) :
      signedModeGen e (Pi.single (xiIdx a p) 1) =
        (if p then (-1 : ℂ) else 1) • Pi.single (xiIdx (e a) p) 1 :=
    signedModeGen_single e true a p
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
  · simp only [LinearMap.comp_apply, hshiftφ, hφ, hξ, map_add, map_smul, smul_add]
  · simp only [LinearMap.comp_apply, hshiftξ, hξ, map_zero, map_smul, smul_zero]

private theorem signedModeMap_partialWick {m : ℕ} (e : Equiv.Perm (Fin m))
    (g : Fin m → ℂ) (hg : ∀ i, g (e i) = -g i) (V : Alg m) :
    signedModeMap e (partialWick g V) = partialWick g (signedModeMap e V) := by
  classical
  let B (i j : Fin m) : ℂ := if j = e i then 1 else 0
  let W (i j : Fin m) : ℂ := if j = e i then -1 else 0
  let f := firstStepGaussianLinearGeneratorMap B W
  let t := phiGen.comp ((signedModeGen e).comp phiEmbedGen)
  have hcov : (Matrix.of fun i j => ∑ a, ∑ b, B i a * (Matrix.diagonal g) a b * W j b) =
      Matrix.diagonal g := by
    ext i j
    simp only [Matrix.of_apply, B, W, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : i = j
    · subst j
      simp [hg]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (fun h' => h (e.injective h'))]
  have hξ (a : Fin m) (p : Bool) :
      signedModeGen e (Pi.single (xiIdx a p) 1) =
        (if p then (-1 : ℂ) else 1) • Pi.single (xiIdx (e a) p) 1 :=
    signedModeGen_single e true a p
  have hφ (a : Fin m) (p : Bool) :
      signedModeGen e (Pi.single (phiIdx a p) 1) =
        (if p then (-1 : ℂ) else 1) • Pi.single (phiIdx (e a) p) 1 :=
    signedModeGen_single e false a p
  have hp (a : Fin m) (p : Bool) : (phiIdx a p).val < 2*m := by
    change 2*a.val+(if p then 1 else 0) < 2*m
    split_ifs <;> omega
  have hx (a : Fin m) (p : Bool) : 2*m ≤ (xiIdx a p).val := by
    change 2*m+2*a.val+(if p then 1 else 0) ≥ 2*m
    omega
  have hb (a : Fin m) : f (blackVector a) = blackVector (e a) := by
    simp [f, B]
  have hw (a : Fin m) : f (whiteVector a) = -whiteVector (e a) := by
    simp [f, W]
  have hsplit :
      (xiGen.prod phiGen).comp (signedModeGen e) =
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
          neg_smul, map_neg, Prod.neg_mk, neg_zero, hb, hw]
  have hembed : (signedModeGen e).comp phiEmbedGen = phiEmbedGen.comp t := by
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
  have hs : splitAlg (signedModeMap e V) =
      ExteriorAlgebra.map (f.prodMap t) (splitAlg V) := by
    unfold signedModeMap splitAlg
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsplit,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hs]
  rw [externalCovarianceFunctional_colourLinear_naturality, hcov]
  unfold signedModeMap phiEmbed
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hembed,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

private theorem signedModeMap_logNormalized {m : ℕ} (e : Equiv.Perm (Fin m)) (V : Alg m) :
    signedModeMap e (logNormalized V) = logNormalized (signedModeMap e V) := by
  simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, signedModeMap_scalarPart]

namespace GMT20Parameters

/-- Central inversion on the antiperiodic infrared mode carrier. -/
noncomputable def irModeInversion {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L) :
    Equiv.Perm (Fin (irDim c0 L)) :=
  let e : Equiv.Perm (IRPair c0 L) :=
    { toFun := fun a => (⟨invertAntiperiodic a.1.1,
        invertAntiperiodic_mem_irModes c0 hc hL a.1.2⟩, a.2)
      invFun := fun a => (⟨invertAntiperiodic a.1.1,
        invertAntiperiodic_mem_irModes c0 hc hL a.1.2⟩, a.2)
      left_inv := fun a => Prod.ext (Subtype.ext (invertAntiperiodic_involutive a.1.1)) rfl
      right_inv := fun a => Prod.ext (Subtype.ext (invertAntiperiodic_involutive a.1.1)) rfl }
  (irEquiv c0 L).symm.trans (e.trans (irEquiv c0 L))

/-- The absorbed covariance changes sign under central inversion, for every
ratio, shell and positive finite period. -/
theorem shellCovariance_irModeInversion (P : GMT20Parameters) {c0 L : ℝ}
    (hc : 0 < c0) (hL : 0 < L) (k : ℕ) (z : ℂ) (i : Fin (irDim c0 L)) :
    P.shellCovariance c0 L k z (irModeInversion hc hL i) =
      -P.shellCovariance c0 L k z i := by
  let a := (irEquiv c0 L).symm i
  have he : (irEquiv c0 L).symm (irModeInversion hc hL i) =
      (⟨invertAntiperiodic a.1.1, invertAntiperiodic_mem_irModes c0 hc hL a.1.2⟩,a.2) := by
    simp [irModeInversion,a]
  unfold shellCovariance modeMomentum
  rw [he]
  change (L : ℂ)^2 * _ / _ = -((L : ℂ)^2 * P.absorbedShell c0 k z
    (adaptedMode L a.1.1) / P.dispersion a.2 (P.chart (adaptedMode L a.1.1)))
  rw [adaptedMode_invertAntiperiodic]
  simp only [mul_div_assoc]
  rw [← shellMultiplier, P.shellMultiplier_neg, shellMultiplier, mul_neg]

private theorem signedModeMap_phiMode {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L)
    (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    signedModeMap (irModeInversion hc hL) (phiMode c0 L p n w) =
      (if p then (-1 : ℂ) else 1) • phiMode c0 L p (invertAntiperiodic n) w := by
  classical
  by_cases hn : n ∈ irModes c0 L
  · rw [phiMode, dite_eq_left hn, phiMode, dite_eq_left (invertAntiperiodic_mem_irModes c0 hc hL hn),
      signedModeMap_phi]
    simp [irModeInversion]
  · have hni : invertAntiperiodic n ∉ irModes c0 L := fun hi => by
      have he := invertAntiperiodic_mem_irModes c0 hc hL hi
      rw [invertAntiperiodic_involutive n] at he
      exact hn he
    simp [phiMode, hn, hni]

private theorem sum_irModes_invertAntiperiodic {A : Type*} [AddCommMonoid A]
    {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L) (f : ℤ × ℤ → A) :
    (∑ n ∈ irModes c0 L, f (invertAntiperiodic n)) = ∑ n ∈ irModes c0 L, f n := by
  apply Finset.sum_bij' (fun n _ => invertAntiperiodic n) (fun n _ => invertAntiperiodic n)
  · exact fun _ hn => invertAntiperiodic_mem_irModes c0 hc hL hn
  · exact fun _ hn => invertAntiperiodic_mem_irModes c0 hc hL hn
  · exact fun n _ => invertAntiperiodic_involutive n
  · exact fun n _ => invertAntiperiodic_involutive n
  · intros
    rfl

private theorem signedModeMap_localQuartic {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L) :
    signedModeMap (irModeInversion hc hL) (localQuartic c0 L) = localQuartic c0 L := by
  simp only [localQuartic, map_smul, map_sum, map_mul, signedModeMap_phiMode hc hL,
    Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul, neg_mul, mul_neg,
    neg_neg]
  have hbalance (a b c : ℤ × ℤ) : invertAntiperiodic (a-b+c) =
      invertAntiperiodic a - invertAntiperiodic b + invertAntiperiodic c := by
    apply Prod.ext <;> simp [invertAntiperiodic] <;> ring
  simp only [hbalance]
  apply congrArg (((L : ℂ)^6)⁻¹ • ·)
  let f (a b c : ℤ × ℤ) :=
    phiMode c0 L true a 1 * phiMode c0 L false b 1 * phiMode c0 L true c (-1) *
      phiMode c0 L false (a-b+c) (-1)
  let S := irModes c0 L
  let e := invertAntiperiodic
  change (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f (e a) (e b) (e c)) =
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f a b c
  rw [sum_irModes_invertAntiperiodic hc hL (fun a => ∑ b ∈ S, ∑ c ∈ S, f a (e b) (e c))]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_irModes_invertAntiperiodic hc hL (fun b => ∑ c ∈ S, f a b (e c))]
  apply Finset.sum_congr rfl
  intro b _
  exact sum_irModes_invertAntiperiodic hc hL (f a b)

private theorem signedModeMap_localQuadratic {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L)
    (grad : ℤˣ → ℂ × ℂ) :
    signedModeMap (irModeInversion hc hL) (localQuadratic c0 L 0 grad) =
      localQuadratic c0 L 0 grad := by
  simp only [localQuadratic, Pi.zero_apply, zero_add, map_smul, map_sum, map_mul,
    signedModeMap_phiMode hc hL, Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul,
    neg_mul, smul_neg]
  congr 1
  conv_rhs => rw [← sum_irModes_invertAntiperiodic hc hL]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro w _
  rw [adaptedMode_invertAntiperiodic]
  simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, neg_mul, ← neg_add, neg_smul]

private theorem twoPointKernel_signedModeMap {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L)
    (V : Alg (irDim c0 L)) (n : ℤ × ℤ) (w : ℤˣ) :
    twoPointKernel c0 L (signedModeMap (irModeInversion hc hL) V) (invertAntiperiodic n) w =
      -twoPointKernel c0 L V n w := by
  classical
  by_cases hn : n ∈ irModes c0 L
  · have he : irModeInversion hc hL (irEquiv c0 L (⟨n,hn⟩,w)) =
      irEquiv c0 L (⟨invertAntiperiodic n,invertAntiperiodic_mem_irModes c0 hc hL hn⟩,w) := by
      simp [irModeInversion]
    rw [twoPointKernel, dite_eq_left (invertAntiperiodic_mem_irModes c0 hc hL hn),
      twoPointKernel, dite_eq_left hn, ← he, signedModeMap_pairCoeff, mul_neg]
  · have hi : invertAntiperiodic n ∉ irModes c0 L := fun h => by
      have he := invertAntiperiodic_mem_irModes c0 hc hL h
      rw [invertAntiperiodic_involutive n] at he
      exact hn he
    simp [twoPointKernel, hn, hi]

private theorem finiteLocalValues_nu_eq_zero_of_invariant {c0 L : ℝ} (hc : 0 < c0)
    (hL : 0 < L) (V : Alg (irDim c0 L))
    (hV : signedModeMap (irModeInversion hc hL) V = V) (w : ℤˣ) :
    (finiteLocalValues c0 L V).nu w = 0 := by
  have h₁ := twoPointKernel_signedModeMap hc hL V (0,0) w
  have h₂ := twoPointKernel_signedModeMap hc hL V (0,-1) w
  rw [hV] at h₁ h₂
  norm_num [invertAntiperiodic] at h₁ h₂
  simp only [finiteLocalValues, h₁,h₂]
  ring

/-- Central inversion is preserved by the actual finite reference step
when the quadratic value counterterm vanishes. -/
theorem pureLocalStep_signedModeMap_of_nu_eq_zero (P : GMT20Parameters) {c0 L : ℝ}
    (hc : 0 < c0) (hL : 0 < L) (t : ℝ) (k : ℕ) (r : LocalValues)
    (hr : r.nu = 0) (V : Alg (irDim c0 L))
    (hV : signedModeMap (irModeInversion hc hL) V = V) :
    signedModeMap (irModeInversion hc hL) (P.pureLocalStep c0 t k r L V) =
      P.pureLocalStep c0 t k r L V := by
  simp only [pureLocalStep, signedModeMap_logNormalized,
    signedModeMap_partialWick _ _ (P.shellCovariance_irModeInversion hc hL _ _),
    expTrunc, map_sum, map_smul, map_pow, signedModeMap_substitute, map_add,
    signedModeMap_rescaleEven, map_sub, hV, hr, signedModeMap_localQuadratic hc hL,
    signedModeMap_localQuartic hc hL]

/-- The quadratic value in the prescribed-history recursion vanishes
at every scale and positive finite volume. This uses the exact paired
torus readout and applies before the convergence of either slope. -/
theorem pureLocalPotential_finiteLocalValues_nu_eq_zero (P : GMT20Parameters) {c0 : ℝ}
    (hc : 0 < c0) (t : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L) (w : ℤˣ) :
    (finiteLocalValues c0 L (P.pureLocalPotential c0 t k L)).nu w = 0 := by
  have hInv (j : ℕ) : ∀ (L : ℝ) (hL : 0 < L),
      signedModeMap (irModeInversion hc hL) (P.pureLocalPotential c0 t j L) =
        P.pureLocalPotential c0 t j L := by
    induction j with
    | zero => intro L hL; exact map_zero _
    | succ j ih =>
      intro L hL
      have hr : (limitLocalValues c0 (P.pureLocalPotential c0 t j)).nu = 0 := by
        funext w
        apply Filter.Tendsto.limUnder_eq
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        exact (finiteLocalValues_nu_eq_zero_of_invariant hc hu _ (ih u hu) w).symm
      exact P.pureLocalStep_signedModeMap_of_nu_eq_zero hc hL t j _ hr _ (ih L hL)
  exact finiteLocalValues_nu_eq_zero_of_invariant hc hL _ (hInv k L hL) w

/-- The actual finite-to-limit defect has an identically zero value
component. The slope and quartic components can be estimated separately. -/
theorem pureLocalPotential_localValueDefect_nu_eq_zero (P : GMT20Parameters) {c0 : ℝ}
    (hc : 0 < c0) (t : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L) (w : ℤˣ) :
    (finiteLocalValues c0 L (P.pureLocalPotential c0 t k L)).nu w -
      (limitLocalValues c0 (P.pureLocalPotential c0 t k)).nu w = 0 := by
  rw [P.pureLocalPotential_finiteLocalValues_nu_eq_zero hc t k hL]
  have hlim : (limitLocalValues c0 (P.pureLocalPotential c0 t k)).nu w = 0 := by
    apply Filter.Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    exact (P.pureLocalPotential_finiteLocalValues_nu_eq_zero hc t k hu w).symm
  rw [hlim, sub_self]

end GMT20Parameters

end TiltedIsing.Impl.Reference
