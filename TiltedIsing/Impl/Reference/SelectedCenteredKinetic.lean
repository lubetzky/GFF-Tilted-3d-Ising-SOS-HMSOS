-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import Mathlib.Tactic

/-! # Localizing the kinetic subtraction in the centered ordinary shell

The connected coefficients used by the vacuum and the selected pair see
only the shell frequencies and the external probe. A smooth cutoff equal
to one on these frequencies gives a position-space representative of the
actual kinetic subtraction (the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private def blockMode {m : ℕ} (i : Fin (4*m)) : Fin m :=
  ⟨(if i.val < 2*m then i.val else i.val - 2*m) / 2, by
    have := i.isLt
    split_ifs <;> omega⟩

private theorem blockMode_phi {m : ℕ} (a : Fin m) (p : Bool) :
    blockMode (phiIdx a p) = a := by
  apply Fin.ext
  have := a.isLt
  cases p <;> simp only [blockMode, phiIdx, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [if_pos (by omega)] <;> omega

private theorem blockMode_xi {m : ℕ} (a : Fin m) (p : Bool) :
    blockMode (xiIdx a p) = a := by
  apply Fin.ext
  have := a.isLt
  cases p <;> simp only [blockMode, xiIdx, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [if_neg (by omega)] <;> omega

private theorem torus_rescale {m : ℕ} (f : Fin (4*m) → ℂ) (z : ℂ) (V : Alg m) :
    torus f (rescaleEven z V) = rescaleEven z (torus f V) := by
  have h : (torus f).toLinearMap ∘ₗ rescaleEven z = rescaleEven z ∘ₗ (torus f).toLinearMap := by
    apply (basis m).ext
    intro S
    simp only [LinearMap.comp_apply, rescaleEven, Module.Basis.constr_basis,
      AlgHom.toLinearMap_apply, torus_basis, map_smul, smul_smul]
    exact congrArg (· • basis m S) (mul_comm _ _)
  exact LinearMap.congr_fun h V

private theorem torus_substitute_of_mode {m : ℕ} (f : Fin m → ℂ) (V : Alg m) :
    let F := torus (f ∘ blockMode)
    F (substitute V) = substitute (F V) := by
  intro F
  have h : F.comp substitute = (substitute : Alg m →ₐ[ℂ] Alg m).comp F := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℂ (Fin (4*m))).ext
    intro i
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      ← single_eq_basisFun]
    change F (substitute (gen i)) = substitute (F (gen i))
    by_cases hi : i.val < 2*m
    · let a : Fin m := ⟨i.val / 2, by omega⟩
      let p : Bool := decide (i.val % 2 = 1)
      have hp : i = phiIdx a p := by
        apply Fin.ext
        by_cases he : i.val % 2 = 1 <;> simp [a, p, phiIdx, he] <;> omega
      rw [hp]
      change F (substitute (phi p a)) = substitute (F (phi p a))
      have hφ : F (phi p a) = f a • phi p a := by
        simp [F, phi, torus_gen, blockMode_phi]
      have hξ : F (xi p a) = f a • xi p a := by
        simp [F, xi, torus_gen, blockMode_xi]
      have hadd : substitute (phi p a) = phi p a + xi p a := by
        simp only [substitute, phi, xi, gen, ExteriorAlgebra.map_apply_ι, shiftGen_phiIdx, map_add]
      rw [hadd, map_add, hφ, hξ, ← smul_add, map_smul, hadd]
    · have hz : substitute (gen i) = 0 := by
        rw [substitute, gen, ExteriorAlgebra.map_apply_ι]
        rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis, dif_neg hi, map_zero]
      rw [hz, map_zero]
      simp [F, torus_gen, hz]
  exact AlgHom.congr_fun h V

private theorem projectedWick_modeMask {m : ℕ} (cov : Fin m → ℂ)
    (A : Finset (Fin m)) (hA : ∀ a ∉ A, cov a = 0)
    (T : Finset (Fin (4*m))) (hT : ∀ i ∈ T, blockMode i ∈ A) :
    let R := torus (fun i => if i ∈ T then 1 else 0)
    let Q := torus (fun i => if blockMode i ∈ A then 1 else 0)
    ∀ Y, R (partialWick cov (Q Y)) = R (partialWick cov Y) := by
  classical
  intro R Q
  have h : (R.toLinearMap ∘ₗ partialWick cov) ∘ₗ Q.toLinearMap =
      R.toLinearMap ∘ₗ partialWick cov := by
    apply (basis m).ext
    intro S
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Q, torus_basis, map_smul]
    by_cases hkeep : ∀ i ∈ S, blockMode i ∈ A
    · rw [Finset.prod_eq_one (fun i hi => ite_eq_left (hkeep i hi)), one_smul]
    · push_neg at hkeep
      obtain ⟨i, hi, hiA⟩ := hkeep
      suffices R (partialWick cov (basis m S)) = 0 by rw [this, smul_zero]
      unfold partialWick
      rw [Module.Basis.constr_basis]
      split_ifs with hclosed
      · rw [map_smul]
        by_cases hφ : i.val < 2*m
        · have hiT : i ∉ T := fun ht => hiA (hT i ht)
          have hf : i ∈ S.filter InPhiBlock := mem_filter.mpr ⟨hi, hφ⟩
          rw [show R (basis m (S.filter InPhiBlock)) = 0 by
            dsimp only [R]
            rw [torus_basis, Finset.prod_eq_zero hf (ite_eq_right hiT), zero_smul], smul_zero]
        · let a := blockMode i
          let p : Bool := decide ((i.val - 2*m) % 2 = 1)
          have he : i = xiIdx a p := by
            apply Fin.ext
            by_cases hp : (i.val - 2*m) % 2 = 1 <;>
              simp [a, p, blockMode, hφ, xiIdx, hp] <;> omega
          have hk : xiIdx a false ∈ S := by
            cases hp : p
            · rwa [he, hp] at hi
            · exact (hclosed a).mpr (by rwa [he, hp] at hi)
          rw [Finset.prod_eq_zero (show a ∈ xiPairs S by simp [xiPairs, hk])
            (hA a hiA), zero_smul]
      · exact map_zero _
  exact LinearMap.congr_fun h

private theorem projectedStepLog_congr {m : ℕ} (cov : Fin m → ℂ)
    (A : Finset (Fin m)) (hA : ∀ a ∉ A, cov a = 0)
    (T : Finset (Fin (4*m))) (hT : ∀ i ∈ T, blockMode i ∈ A)
    (V V' : Alg m)
    (hV : torus (fun i => if blockMode i ∈ A then 1 else 0) V =
      torus (fun i => if blockMode i ∈ A then 1 else 0) V') (n : ℕ) :
    let R := torus (fun i => if i ∈ T then 1 else 0)
    R (stepLogCoefficient cov (substitute V) n) =
      R (stepLogCoefficient cov (substitute V') n) := by
  intro R
  let Q := torus (fun i => if blockMode i ∈ A then 1 else 0)
  have hX : Q (substitute V) = Q (substitute V') := by
    have hh (Y : Alg m) : Q (substitute Y) = substitute (Q Y) :=
      torus_substitute_of_mode (fun a => if a ∈ A then 1 else 0) Y
    rw [hh, hh, hV]
  have hpow (k : ℕ) :
      R (partialWick cov ((substitute V)^k)) = R (partialWick cov ((substitute V')^k)) := by
    calc
      _ = R (partialWick cov (Q ((substitute V)^k))) :=
        (projectedWick_modeMask cov A hA T hT _).symm
      _ = R (partialWick cov (Q ((substitute V')^k))) := by rw [map_pow Q, map_pow Q, hX]
      _ = _ := projectedWick_modeMask cov A hA T hT _
  simp only [stepLogCoefficient, firstSourceOrdinaryLogCoefficient_map_algHom]
  congr 1
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  change R (((k.factorial : ℂ)⁻¹) • partialWick cov ((substitute V)^k)) =
    R (((k.factorial : ℂ)⁻¹) • partialWick cov ((substitute V')^k))
  rw [map_smul, map_smul, hpow]

/-- A smooth representative of the kinetic symbol on shell `j`.
The cutoff has its unit plateau throughout the support of that shell.
The sign is in the external order `φ⁺φ⁻` of `localQuadratic`. -/
@[expose] noncomputable def nativeCenteredKineticSymbol (P : GMT20Parameters)
    (c : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  (P.irCutoff (2*c) j q : ℂ) *
    ((q.1 : ℂ) * (z * Complex.I * P.sqrtDisc) +
      (q.2 : ℂ) * (-z * ((w : ℤ) : ℂ) * P.sqrtDisc))

/-- This counterterm is sampled on the original finite exterior carrier. -/
@[expose] noncomputable def nativeCenteredKinetic (P : GMT20Parameters)
    (c L : ℝ) (j : ℕ) (z : ℂ) : Alg (irDim c L) :=
  ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c L, ∑ w : ℤˣ,
    nativeCenteredKineticSymbol P c j z w (adaptedMode L n) •
      (phiMode c L true n w * phiMode c L false n w)

private theorem irCutoff_double_eq_one (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    (j : ℕ) {q : ℝ × ℝ} (hq : planeNorm q ≤ c / 2 ^ j) :
    P.irCutoff (2*c) j q = 1 := by
  unfold irCutoff irProfile
  apply P.chi.eq_one
  rw [div_le_one (by positivity)]
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mp hq
  linarith [mul_comm ((2 : ℝ)^j) (planeNorm q)]

private theorem masked_localKinetic_eq (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (L : ℝ) (j : ℕ) (z : ℂ) :
    let A := lowShellModes c L j
    let Q := torus (fun i => if blockMode i ∈ A then 1 else 0)
    Q (localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))) =
      Q (nativeCenteredKinetic P c L j z) := by
  classical
  intro A Q
  simp only [localQuadratic, nativeCenteredKinetic, zero_add, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro w _
  let a := irEquiv c L (⟨n, hn⟩, w)
  by_cases ha : a ∈ A
  · have hq : planeNorm (adaptedMode L n) ≤ c / 2^j := by
      simpa [A, lowShellModes, a] using ha
    simp [nativeCenteredKineticSymbol, irCutoff_double_eq_one P hc j hq]
  · have hQ (b : Bool) : Q (phiMode c L b n w) = 0 := by
      simp only [Q, phiMode, dite_eq_left hn, phi, torus_gen, blockMode_phi]
      change (if a ∈ A then (1 : ℂ) else 0) • gen (phiIdx a b) = 0
      simp [ha]
    simp only [map_mul, hQ, mul_zero, smul_zero]

/-- Throughout the centered covariance pencil, the signed vacuum and
any diagonal pair supported in the shell mask are unchanged by
localizing the kinetic symbol. The field division and incoming ratio
are those of the actual finite ordinary input. -/
theorem nativeCenteredLogCoefficient_mode_eq_localizedKinetic
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (n : ℕ)
    (p : ℤ × ℤ) (hmesh : planeNorm (adaptedMode L p) ≤ packet7InitialRadius D / 2^j) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
    let cov := fun a => nativeReceivingCovariance D g L j a *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x a)
    let U := nativeCenteredLogCoefficient D g w L j x τ n
    let U' := stepLogCoefficient cov
      (substitute (rescaleEven (1 + z)⁻¹ (V - nativeCenteredKinetic P c L j z))) n
    scalarPart U = scalarPart U' ∧
      nativeSourceProbe c L p w w U = nativeSourceProbe c L p w w U' := by
  classical
  intro c P z V cov U U'
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let A := lowShellModes c L j
  have hcov (a : Fin (irDim c L)) (ha : a ∉ A) : cov a = 0 := by
    have h := P.shellCovariance_eq_zero_off_lowShellModes c hc L j z a ha
    change P.shellCovariance c L j z a * _ = 0
    rw [h, zero_mul]
  have hUV (T : Finset (Fin (4 * irDim c L))) (hT : ∀ i ∈ T, blockMode i ∈ A) :
      (basis _).coord T U = (basis _).coord T U' := by
    let Q := torus (fun i => if blockMode i ∈ A then 1 else 0)
    have he : Q (gmt20NativeShellInput P c L z V) =
        Q (rescaleEven (1+z)⁻¹ (V - nativeCenteredKinetic P c L j z)) := by
      let K := localQuadratic c L (fun _ => 0) (fun v =>
        (z * Complex.I * P.sqrtDisc, -z * ((v : ℤ) : ℂ) * P.sqrtDisc))
      have hk : Q K = Q (nativeCenteredKinetic P c L j z) :=
        masked_localKinetic_eq P hc L j z
      have h (Y : Alg (irDim c L)) : Q (rescaleEven (1+z)⁻¹ Y) =
          rescaleEven (1+z)⁻¹ (Q Y) := torus_rescale _ _ _
      change Q (rescaleEven (1+z)⁻¹ (V - K)) =
        Q (rescaleEven (1+z)⁻¹ (V - nativeCenteredKinetic P c L j z))
      rw [h, h]
      simp only [map_sub, hk]
    have h := projectedStepLog_congr cov A hcov T hT _ _ he n
    let R := torus (fun i => if i ∈ T then 1 else 0)
    change R U = R U' at h
    have hcoord (Y : Alg (irDim c L)) : (basis _).coord T (R Y) = (basis _).coord T Y := by
      simp only [R, Module.Basis.coord_apply, repr_torus]
      rw [Finset.prod_eq_one (fun i hi => ite_eq_left hi), one_mul]
    simpa only [hcoord] using congrArg ((basis _).coord T) h
  refine ⟨hUV ∅ (by simp), ?_⟩
  unfold nativeSourceProbe
  split
  · rename_i hn
    let a := irEquiv c L (⟨p, hn⟩, w)
    have ha : a ∈ A := by simpa [a, A, lowShellModes] using hmesh
    have hT : ∀ i ∈ ({phiIdx a true, phiIdx a false} : Finset _), blockMode i ∈ A := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa only [blockMode_phi] using ha
      · rw [mem_singleton.mp hi, blockMode_phi]
        exact ha
    simp only [LinearMap.smul_apply]
    rw [hUV _ hT]
  · simp

/-- Throughout the centered covariance pencil, the signed vacuum and
selected pair at every ordinary order are unchanged by localizing the
kinetic symbol. Field division is performed once using the same native
ratio. The retained-mode condition on the selected pair holds eventually
at fixed depth by the native momentum mesh limit. -/
theorem nativeCenteredLogCoefficient_eq_localizedKinetic
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (n : ℕ)
    (hmesh : planeNorm (adaptedMode L (0, 0)) ≤ packet7InitialRadius D / 2^j) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
    let cov := fun a => nativeReceivingCovariance D g L j a *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x a)
    let U := nativeCenteredLogCoefficient D g w L j x τ n
    let U' := stepLogCoefficient cov
      (substitute (rescaleEven (1 + z)⁻¹ (V - nativeCenteredKinetic P c L j z))) n
    scalarPart U = scalarPart U' ∧
      nativeOutgoingProbe D g w L (j+1) U = nativeOutgoingProbe D g w L (j+1) U' := by
  intro c P z V cov U U'
  have h := nativeCenteredLogCoefficient_mode_eq_localizedKinetic D g w L j x τ n (0,0) hmesh
  exact ⟨h.1, congrArg ((nativeDivisor D g (j+1))⁻¹ * ·) h.2⟩

/-- The fixed readout mode lies in the shell's retained momentum
region at every sufficiently large period, at each fixed depth. -/
theorem eventually_selectedProbe_in_lowShell (D : AdaptedInfraredCutoffData) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      planeNorm (adaptedMode L (0, 0)) ≤ packet7InitialRadius D / 2^j := by
  have hc : 0 < packet7InitialRadius D := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hd : Tendsto (fun L : ℝ => 2 * Real.pi / L * (1/2 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * Real.pi)).div_atTop (tendsto_id (α := ℝ))
    simpa using h.mul_const (1/2 : ℝ)
  have hsum : Tendsto (fun L : ℝ =>
      (adaptedMode L (0, 0)).1^2 + (adaptedMode L (0, 0)).2^2) atTop (𝓝 0) := by
    simpa [adaptedMode] using (hd.pow 2).add (hd.pow 2)
  have hR : 0 < packet7InitialRadius D / (2 : ℝ)^j := div_pos hc (by positivity)
  filter_upwards [hsum.eventually (ge_mem_nhds (sq_pos_of_pos hR))] with L hL
  exact (Real.sqrt_le_sqrt hL).trans_eq (Real.sqrt_sq hR.le)

end TiltedIsing.Impl.Reference.Packet7R1
