-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticBareReadout
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import all TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import Mathlib.Tactic

/-! # The linear UV quartic coefficient of the selected C.3 action -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters TiltedIsing.Impl.RG

private theorem firstQuartic_coord_ιMulti_eq_zero {m d k : ℕ}
    (v : Fin k → Gen m) (F : Gen m →ₗ[ℂ] Gen d)
    (U : Finset (Fin (4*d))) (hk : U.card ≠ k) :
    (basis d).coord U (ExteriorAlgebra.map F (ExteriorAlgebra.ιMulti ℂ k v)) = 0 := by
  rw [ExteriorAlgebra.map_apply_ιMulti]
  let Y := ExteriorAlgebra.ιMulti ℂ k (F ∘ v)
  have hscale : torus (fun _ : Fin (4*d) => (2 : ℂ)) Y = (2 : ℂ)^k • Y := by
    have hdiag : diagGen (fun _ : Fin (4*d) => (2 : ℂ)) =
        (2 : ℂ) • (LinearMap.id : Gen d →ₗ[ℂ] Gen d) := by
      ext x i
      simp [diagGen]
    rw [torus, hdiag, ExteriorAlgebra.map_apply_ιMulti]
    change (ExteriorAlgebra.ιMulti ℂ k) (fun i => (2 : ℂ) • (F ∘ v) i) = _
    rw [AlternatingMap.map_smul_univ]
    simp only [Y, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := repr_torus (fun _ : Fin (4*d) => (2 : ℂ)) Y U
  simp only [hscale, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.prod_const] at h
  have hpow : (2 : ℂ)^k ≠ (2 : ℂ)^U.card := by
    exact_mod_cast ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective.ne hk.symm)
  by_contra hne
  change (basis d).repr Y U ≠ 0 at hne
  exact hpow ((mul_left_inj' hne).mp h)

private theorem firstQuartic_wick_eq_phiProjection {m d k : ℕ} (C : Fin m → ℂ)
    (F : Gen m →ₗ[ℂ] Gen d) (v : Fin k → Gen m) (U : Finset (Fin (4*d)))
    (hU : U.card = k) :
    (basis d).coord U (ExteriorAlgebra.map F (partialWick C (ExteriorAlgebra.ιMulti ℂ k v))) =
    (basis d).coord U (ExteriorAlgebra.map F
      (ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (ExteriorAlgebra.ιMulti ℂ k v))) := by
  classical
  let Y := ExteriorAlgebra.ιMulti ℂ k v
  change (basis d).coord U (ExteriorAlgebra.map F (partialWick C Y)) =
    (basis d).coord U (ExteriorAlgebra.map F (ExteriorAlgebra.map (phiEmbedGen.comp phiGen) Y))
  rw [← (basis m).sum_repr Y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card = k
  · congr 1
    by_cases hphi : ∀ i ∈ S, InPhiBlock i
    · have hfilter : S.filter InPhiBlock = S := Finset.filter_eq_self.mpr hphi
      have hxi (a : Fin m) (p : Bool) : xiIdx a p ∉ S := by
        intro hi
        have h := hphi _ hi
        simp only [InPhiBlock, xiIdx] at h
        omega
      have hclosed : XiPairClosed S := fun a => by simp [hxi]
      rw [partialWick, Module.Basis.constr_basis, ite_eq_left hclosed, hfilter]
      have hpairs : xiPairs S = ∅ := by simp [xiPairs, hxi]
      rw [hpairs, Finset.prod_empty, one_smul, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
      exact congrArg (fun x => (basis d).coord U (ExteriorAlgebra.map F x))
        (phiEmbed_map_phiGen_basis hphi).symm
    · obtain ⟨i, hi, hfast⟩ := not_forall₂.mp hphi
      have hcard : (S.filter InPhiBlock).card < k :=
        (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, hfast⟩)).trans_eq hS
      have hzero : (basis d).coord U (ExteriorAlgebra.map F (basis m (S.filter InPhiBlock))) = 0 := by
        rw [basis_eq_ιMulti_self]
        exact firstQuartic_coord_ιMulti_eq_zero _ F U (by omega)
      have hproj : ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (basis m S) = 0 := by
        rw [map_basis_eq_ιMulti]
        obtain ⟨j, hj⟩ := (Finset.mem_image.mp (by rwa [Finset.image_orderEmbOfFin_univ S rfl] :
          i ∈ Finset.univ.image (S.orderEmbOfFin rfl)))
        refine (ExteriorAlgebra.ιMulti ℂ S.card).map_coord_zero j ?_
        rw [hj.2, LinearMap.comp_apply, phiGen_single, phiPart_of_le (by
          simpa only [InPhiBlock, not_lt] using hfast), map_zero]
      rw [hproj, map_zero, map_zero, partialWick, Module.Basis.constr_basis]
      split_ifs <;> simp [hzero]
  · have h := firstQuartic_coord_ιMulti_eq_zero v (LinearMap.id : Gen m →ₗ[ℂ] Gen m) S hS
    rw [ExteriorAlgebra.map_id, AlgHom.id_apply] at h
    change (basis m).repr Y S = 0 at h
    rw [h, zero_smul, zero_smul]

private theorem firstQuartic_phiProjection_substitute_field (P : GMT20Parameters)
    (χ : GMT20NativeUVProfile) (L : ℝ) (N : ℤ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    let b := gmt20NativeUVRadius N
    let x := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
    ExteriorAlgebra.map (phiEmbedGen.comp phiGen)
      (substitute (m := irDim b L) x) = x := by
  intro b x
  dsimp only [x]
  by_cases hx : χ.cutoff P L N n = 0
  · simp only [hx, ite_true, map_zero]
  rw [ite_eq_right hx]
  unfold phiMode
  split_ifs with hn
  · let a := irEquiv b L (⟨n, hn⟩, w)
    change ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (substitute (phi p a)) = phi p a
    have hlt : (phiIdx a p).val < 2 * irDim b L := by
      have := a.isLt
      simp only [phiIdx]
      split_ifs <;> omega
    have hge : 2 * irDim b L ≤ (xiIdx a p).val := by
      simp only [xiIdx]
      omega
    simp only [phi, gen, substitute, ExteriorAlgebra.map_apply_ι, shiftGen_phiIdx, map_add,
      LinearMap.comp_apply, phiGen_single, phiPart_of_le hge, phiEmbedGen_phiPart hlt,
      map_zero, add_zero]
  · rw [map_zero, map_zero]

private theorem firstQuartic_stepLogCoefficient_one {m : ℕ} (C : Fin m → ℂ) (X : Alg m) :
    stepLogCoefficient C X 1 = partialWick C X := by
  have hr : (Finset.range (1 + 1)).erase 0 = {1} := by decide
  simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient, hr, firstSourceExternalMomentSeries,
    PowerSeries.coeff_one]

/-- At coupling order one, the degree-four coefficient of the UV log
is its retained bare coefficient. Any Wick contraction consumes two
of the four legs before the retained projection. -/
theorem packet7C3WardUVOrder_one_quartic_coord
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (U : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (hU : U.card = 4) :
    let c := packet7InitialRadius G
    let b := gmt20NativeUVRadius N
    packet7C3WardUVOrder G g L N 1 Fin.elim0 Fin.elim0 U =
      (basis _).coord U (gmt20NativeRestrictModes b c L
        (gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N)) := by
  classical
  intro c b
  let P := packet7C3Parameters G
  let χ := packet7C3UVProfile
  let C := gmt20NativeUVCovariance P χ c L N
  let V := gmt20NativeUVVertex P χ packet7Gaussian g L N
  let F := gmt20NativeRestrictModes b c L
  let E : Alg (irDim b L) →ₐ[ℂ] Alg (irDim b L) :=
    ExteriorAlgebra.map (phiEmbedGen.comp phiGen)
  let field (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :=
    if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
  have horder : packet7C3WardUVOrder G g L N 1 Fin.elim0 Fin.elim0 U =
      (basis _).coord U (F (stepLogCoefficient C (substitute V) 1)) := by
    exact (wardOrdinaryOrder_eq_emptyWord G g L N U 1).symm
  change packet7C3WardUVOrder G g L N 1 Fin.elim0 Fin.elim0 U = (basis _).coord U (F V)
  rw [horder, firstQuartic_stepLogCoefficient_one]
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      ∃ x : Gen (irDim b L), field p n w = ExteriorAlgebra.ι ℂ x := by
    unfold field
    by_cases hχ : χ.cutoff P L N n = 0
    · rw [ite_eq_left hχ]
      exact ⟨0, (map_zero _).symm⟩
    rw [ite_eq_right hχ]
    unfold phiMode
    split_ifs with hmem
    · exact ⟨Pi.single (phiIdx (irEquiv b L (⟨n, hmem⟩, w)) p) 1, rfl⟩
    · exact ⟨0, (map_zero _).symm⟩
  have hrow (i j k : ℤ × ℤ) :
      let Q := field true i 1 * field false j 1 * field true k (-1) * field false (i-j+k) (-1)
      (basis _).coord U (F (partialWick C (substitute Q))) = (basis _).coord U (F Q) := by
    intro Q
    obtain ⟨x₁, hx₁⟩ := hfield true i 1
    obtain ⟨x₂, hx₂⟩ := hfield false j 1
    obtain ⟨x₃, hx₃⟩ := hfield true k (-1)
    obtain ⟨x₄, hx₄⟩ := hfield false (i-j+k) (-1)
    have hQ : Q = ExteriorAlgebra.ιMulti ℂ 4 ![x₁, x₂, x₃, x₄] := by
      simp only [Q, hx₁, hx₂, hx₃, hx₄, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
        List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      simp only [mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hE : E (substitute Q) = Q := by
      simp only [E, Q, map_mul]
      simp only [field, P, χ, b, firstQuartic_phiProjection_substitute_field]
    have hW : (basis _).coord U (F (partialWick C (substitute Q))) =
        (basis _).coord U (F (E (substitute Q))) := by
      rw [hQ, substitute, ExteriorAlgebra.map_apply_ιMulti]
      unfold F gmt20NativeRestrictModes
      exact firstQuartic_wick_eq_phiProjection C _ _ U hU
    rwa [hE] at hW
  simp only [field, b] at hrow
  simp only [V, gmt20NativeUVVertex, map_smul, map_sum, hrow]

end TiltedIsing.Impl.Reference
