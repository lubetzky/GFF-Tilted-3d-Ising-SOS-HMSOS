-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCalibration
import TiltedIsing.Impl.Reference.C3QuarticLimit
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Free initial density on the selected C.3 restart -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem freeInsertion_one {m : ℕ} (X : Alg m) :
    gmt20NativeLogInsertion 1 X = X - algebraMap ℂ (Alg m) (scalarPart X) := by
  simp only [gmt20NativeLogInsertion, scalarPart_one, inv_one, one_smul, sub_self]
  have hsum : (∑ k ∈ Finset.range (4*m+1), (0 : Alg m)^k) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · exact pow_zero _
    · intro k _ hk
      exact zero_pow hk
  rw [hsum, one_mul]

private theorem freeWickPhiPair {m : ℕ} (C : Fin m → ℂ) (a : Fin m) :
    partialWick C (substitute (phi true a * phi false a)) =
      phi true a * phi false a - C a • (1 : Alg m) := by
  have hsub (p : Bool) : substitute (phi p a) = phi p a + xi p a := by
    simp only [phi, xi, gen, substitute, ExteriorAlgebra.map_apply_ι, shiftGen_phiIdx, map_add]
  have hphi (p : Bool) : InPhiBlock (phiIdx a p) := by
    have := a.isLt
    cases p <;> simp [InPhiBlock, phiIdx] <;> omega
  have hxi (p : Bool) : ¬ InPhiBlock (xiIdx a p) := by
    cases p <;> simp [InPhiBlock, xiIdx] <;> omega
  have hpn (b : Fin m) (p q : Bool) : phiIdx a p ≠ xiIdx b q :=
    fun h => by
      have hn : ¬ InPhiBlock (xiIdx b q) := by
        cases q <;> simp [InPhiBlock, xiIdx] <;> omega
      exact hn (h ▸ hphi p)
  have hpp : partialWick C (phi false a * phi true a) = phi false a * phi true a := by
    rw [phi_pair_eq_basis, partialWick, Module.Basis.constr_basis]
    have hClosed : XiPairClosed ({phiIdx a false, phiIdx a true} : Finset _) := by
      intro b
      simp [hpn, Ne.symm]
    have hpairs : xiPairs ({phiIdx a false, phiIdx a true} : Finset _) = ∅ := by
      ext b
      simp [xiPairs, hpn, Ne.symm]
    rw [ite_eq_left hClosed, hpairs, Finset.prod_empty, one_smul, Finset.filter_eq_self.mpr]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hphi false
    · rw [Finset.mem_singleton.mp hi]
      exact hphi true
  have hpx (p q : Bool) : partialWick C (phi p a * xi q a) = 0 := by
    have hlt : phiIdx a p < xiIdx a q := by
      have hp := hphi p
      have hq := hxi q
      unfold InPhiBlock at hp hq
      exact Fin.lt_def.mpr (hp.trans_le (Nat.le_of_not_gt hq))
    rw [phi, xi, ← basis_pair hlt, partialWick, Module.Basis.constr_basis, ite_eq_right]
    intro hClosed
    have h := hClosed a
    cases q <;> simp [hpn, Ne.symm, xiIdx_inj] at h
  have hanti (i j : Fin (4*m)) : gen i * gen j = -(gen j * gen i) := gen_anticomm i j
  rw [map_mul, hsub, hsub, add_mul, mul_add, mul_add, map_add, map_add, map_add]
  rw [show phi true a * phi false a = -(phi false a * phi true a) from hanti _ _,
    map_neg, hpp, hpx, show xi true a * phi false a = -(phi false a * xi true a) from hanti _ _,
    map_neg, hpx, show xi true a * xi false a = -(xi false a * xi true a) from hanti _ _,
    map_neg, partialWick_xi_pair]
  simp [sub_eq_add_neg]

private theorem restrictFreePhi {b c L : ℝ} {n : ℤ × ℤ}
    (hn : n ∈ irModes b L) (ω : ℤˣ) (p : Bool) :
    gmt20NativeRestrictModes b c L (phiMode b L p n ω) = phiMode c L p n ω := by
  classical
  let a := irEquiv b L (⟨n, hn⟩, ω)
  rw [phiMode, dite_eq_left hn]
  change gmt20NativeRestrictModes b c L (gen (phiIdx a p)) = _
  have hi : (phiIdx a p).val < 2 * irDim b L := by
    have := a.isLt
    cases p <;> simp [phiIdx] <;> omega
  have ha : (⟨(phiIdx a p).val / 2, by omega⟩ : Fin (irDim b L)) = a := by
    apply Fin.ext
    cases p <;> simp [phiIdx] <;> omega
  have hp : ((phiIdx a p).val % 2 == 1) = p := by
    cases p <;> simp [phiIdx]
  unfold gen gmt20NativeRestrictModes
  rw [ExteriorAlgebra.map_apply_ι, single_eq_basisFun, Module.Basis.constr_basis, dite_eq_left hi,
    ha, hp, Equiv.symm_apply_apply]
  by_cases h : n ∈ irModes c L
  · rw [phiMode, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [phiMode, dite_eq_right h, dite_eq_right h, map_zero]

private theorem freeCenteredPair {b c L : ℝ} {n : ℤ × ℤ} (hn : n ∈ irModes b L)
    (ω : ℤˣ) (C : Fin (irDim b L) → ℂ) :
    gmt20NativeLogInsertion 1
      (gmt20NativeRestrictModes b c L
        (partialWick C (substitute (phiMode b L true n ω * phiMode b L false n ω)))) =
      phiMode c L true n ω * phiMode c L false n ω := by
  let a := irEquiv b L (⟨n, hn⟩, ω)
  have hmode (p : Bool) : phiMode b L p n ω = phi p a := by rw [phiMode, dite_eq_left hn]
  rw [hmode true, hmode false, freeWickPhiPair, ← hmode true, ← hmode false,
    map_sub, map_mul, restrictFreePhi hn, restrictFreePhi hn, map_smul, map_one, freeInsertion_one]
  simp [scalarPart_mul, scalarPart_phiMode, scalarPart_one, Algebra.algebraMap_eq_smul_one]

private theorem freeSourcePotential_zeroStop
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (L : ℝ) (hL : 0 < L) (ω : ℤˣ) :
    gmt20NativeSourcePotential P χ c v 0 ω ω 0 L =
      (((P.Z : ℂ) * (L : ℂ)^2)⁻¹) •
        ∑ n ∈ irModes c L, phiMode c L true n ω * phiMode c L false n ω := by
  classical
  let A := irModes c L
  let X (n : ℤ × ℤ) := phiMode c L true n ω * phiMode c L false n ω
  let Z := ((P.Z : ℂ) * (L : ℂ)^2)⁻¹
  have hPow : Tendsto (fun N : ℤ => (2 : ℝ)^N) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun x => ?_
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop x)
    exact ⟨k, fun N hN => (by simpa only [zpow_natCast] using hk k le_rfl :
      x ≤ (2 : ℝ)^(k : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) hN)⟩
  have hRadius : Tendsto gmt20NativeUVRadius atTop atTop :=
    hPow.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hCover : ∀ᶠ N : ℤ in atTop, ∀ n ∈ A,
      n ∈ irModes (gmt20NativeUVRadius N) L ∧ χ.cutoff P L N n = 1 := by
    rw [Filter.eventually_all_finset]
    intro n _
    let p := planeNorm (adaptedMode L n)
    filter_upwards [hRadius.eventually_gt_atTop p,
      hPow.eventually_ge_atTop p] with N hb hN
    refine ⟨?_, ?_⟩
    · by_contra h
      exact (not_le_of_gt hb) (le_planeNorm_of_not_mem_irModes (by unfold gmt20NativeUVRadius; positivity) hL h)
    · unfold GMT20NativeUVProfile.cutoff
      rw [P.chartInv_modeMomentum, zpow_neg]
      exact χ.eq_one _ ((inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ)^N)).mpr (by simpa only [mul_one] using hN))
  let Y (N : ℤ) := gmt20NativeLogInsertion (gmt20NativeUVWeight P χ c v 0 L N)
      (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
        (partialWick (gmt20NativeUVCovariance P χ c L N)
          (expTrunc (substitute (gmt20NativeUVVertex P χ v 0 L N)) *
            substitute (gmt20NativeUVInsertion P χ L N ω ω))))
  have hY : ∀ᶠ N in atTop, Y N = Z • ∑ n ∈ A, X n := by
    filter_upwards [hCover] with N hN
    let b := gmt20NativeUVRadius N
    have hweight : expTrunc (substitute (gmt20NativeUVVertex P χ v 0 L N)) = 1 := by
      simp only [gmt20NativeUVVertex, zero_div, zero_smul, map_zero, expTrunc_zero]
    have hordinary : gmt20NativeUVWeight P χ c v 0 L N = 1 := by
      rw [gmt20NativeUVWeight, hweight, partialWick_one, map_one]
    let center : Alg (irDim c L) →ₗ[ℂ] Alg (irDim c L) :=
      LinearMap.id - (Algebra.linearMap ℂ (Alg (irDim c L))).comp scalarPart
    have hcenter (R : Alg (irDim c L)) : center R = gmt20NativeLogInsertion 1 R :=
      (freeInsertion_one R).symm
    have hsum : Y N = Z • ∑ n ∈ irModes b L,
        if χ.cutoff P L N n = 0 then 0 else X n := by
      dsimp only [Y]
      rw [hweight, one_mul, hordinary, ← hcenter, gmt20NativeUVInsertion]
      simp only [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      split_ifs with h
      · simp
      · rw [hcenter, freeCenteredPair hn]
    rw [hsum]
    congr 1
    symm
    refine Finset.sum_subset (fun n hn => (hN n hn).1) (fun n _ hn => ?_) |>.trans ?_
    · simp [X, A, phiMode, hn]
    · exact Finset.sum_congr rfl fun n hn => by
        by_cases ha : n ∈ A
        · simp [(hN n ha).2]
        · simp [X, A, phiMode, ha]
  change (∑ S, (limUnder atTop fun N : ℤ => (basis _).repr (Y N) S) • basis _ S) = _
  have hcoord (S : Finset (Fin (4 * irDim c L))) :
      (limUnder atTop fun N : ℤ => (basis _).repr (Y N) S) =
        (basis _).repr (Z • ∑ n ∈ A, X n) S :=
    (tendsto_const_nhds.congr' (hY.mono fun N h => (congrArg (fun V => (basis _).repr V S) h).symm)).limUnder_eq
  rw [show _ = ∑ S, ((basis _).repr (Z • ∑ n ∈ A, X n) S) • basis _ S from
    Finset.sum_congr rfl (fun S _ => congrArg (fun x : ℂ => x • basis _ S) (hcoord S)),
    Module.Basis.sum_repr]

/-- At zero coupling the density calibration of the actual native
restart is one for each chirality, in the original length units. -/
theorem packet7C3WardInitialDensity_zero (G : AdaptedInfraredCutoffData) (ω : ℤˣ) :
    packet7C3WardInitialDensity G 0 ω = 1 := by
  classical
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let F := gmt20NativeField P packet7C3UVProfile c packet7Gaussian 0
  have hZ : P.Z = 1 := packet7C3_bareField_eq_one G
  have hF (j : ℕ) : F j = 1 := by
    have hz : P.scalarRatio (limitLocalValues c (fun _ => 0)) = 0 := by
      rw [limitLocalValues_zero]
      simp [scalarRatio]
    simp [F, gmt20NativeField, gmt20NativePotential_zero, hz, hZ]
  have hc : 0 < c := by
    unfold c packet7InitialRadius
    exact div_pos (mul_pos (by norm_num) G.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))
  unfold packet7C3WardInitialDensity gmt20NativeRawSource
  rw [show gmt20NativeField P packet7C3UVProfile c packet7Gaussian 0 0 = 1 from hF 0,
    show gmt20NativeField P packet7C3UVProfile c packet7Gaussian 0 1 = 1 from hF 1, one_mul,
    div_one]
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  have hlim : Tendsto (fun L : ℝ => 2 * (Real.pi / L)^2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.pow 2).const_mul 2
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c^2)),
    eventually_gt_atTop (0 : ℝ)] with L hLc hL
  have hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L :=
    minimalModes_mem c hL hc hLc _ (Or.inl rfl)
  rw [dite_eq_left hn, freeSourcePotential_zeroStop P packet7C3UVProfile c packet7Gaussian L hL, hZ,
    Complex.ofReal_one, one_mul]
  let a := irEquiv c L (⟨(0, 0), hn⟩, ω)
  have hab : ¬ phiIdx a true < phiIdx a false := (phiIdx_false_lt_true a).asymm
  change 1 = (L : ℂ)^2 * (if phiIdx a true < phiIdx a false then 1 else -1) *
    (basis _).repr _ {phiIdx a true, phiIdx a false}
  rw [ite_eq_right hab, Finset.pair_comm]
  have hpair : ∀ n ∈ irModes c L,
      pairCoeff (phiMode c L true n ω * phiMode c L false n ω) a =
        if n = (0, 0) then 1 else 0 := by
    intro n hn'
    rw [phiMode, dite_eq_left hn', phiMode, dite_eq_left hn', pairCoeff_phi_pair]
    simp [a, EmbeddingLike.apply_eq_iff_eq]
  let read := - (basis (irDim c L)).coord {phiIdx a false, phiIdx a true}
  have he : pairCoeff (((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c L,
      phiMode c L true n ω * phiMode c L false n ω) a = ((L : ℂ)^2)⁻¹ := by
    change read _ = _
    rw [map_smul, map_sum, smul_eq_mul]
    change ((L : ℂ)^2)⁻¹ * (∑ n ∈ irModes c L,
      pairCoeff (phiMode c L true n ω * phiMode c L false n ω) a) = _
    rw [Finset.sum_congr rfl (fun n hn => hpair n hn), Finset.sum_ite_eq', ite_eq_left hn, mul_one]
  rw [mul_assoc, neg_one_mul]
  change 1 = (L : ℂ)^2 * pairCoeff _ a
  rw [he, mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))]

end TiltedIsing.Impl.Reference
