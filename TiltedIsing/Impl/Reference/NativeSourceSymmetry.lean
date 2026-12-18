-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
public import TiltedIsing.Impl.Reference.C3QuarticQuarterTurnFlow
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.C3QuarticPhaseModes
import all TiltedIsing.Impl.Reference.C3QuarticQuarterTurnShell
import all TiltedIsing.Impl.Reference.C3QuarticPreparedQuarterTurn
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

/-! # Flavour charge and quarter-turn symmetry of the native one-source transfer

The source separates the two diagonal source densities and kills the mixed
ones by the flavour charges and the quarter rotation of the square
antiperiodic grid (the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; the proof of Lemma 5.55 [`lem:reference-density-gaussian`]).

* `nativeChargeMap b L` rescales `φ^±_{n,ω}`, `ξ^±_{n,ω}` by `u_ω^{±1}`
  (`u_1 = 2`, `u_{-1} = 1`). The native potential is invariant at every scale and
  period (`nativePotential_charge`), with no restriction on the coupling.
* The quarter-turn `packet7C3QuarterTurnMap` permutes the modes by
  `n ↦ (-n₂-1, n₁)` and multiplies `φ^+_{n,ω}` by `iω`; the shell covariance is
  covariant and the potential is invariant on the disc.
* Both maps commute with `nativeSourceTransfer`. The unit density is charge
  neutral and an eigenvector of the quarter-turn with eigenvalue `iω`, hence so
  is every trimmed iterate of a birth column.
* Consequences in the native carrier: every charged coefficient of a column
  iterate vanishes (the mixed flavour pairs), and the four-mode local value of the
  opposite diagonal density vanishes at every finite period.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-! ### The flavour charge -/

/-- The charge of a chirality: `2` on chirality `1`, `1` on `-1`. -/
@[expose] noncomputable def nativeChiralityCharge (w : ℤˣ) : ℂ := if w = 1 then 2 else 1

theorem nativeChiralityCharge_ne_zero (w : ℤˣ) : nativeChiralityCharge w ≠ 0 := by
  unfold nativeChiralityCharge
  split <;> norm_num

/-- The weight of a generator: the chirality charge on plus fields and its
inverse on minus fields, in both blocks. -/
@[expose] noncomputable def nativeChargeWeight (b L : ℝ) (i : Fin (4 * irDim b L)) : ℂ :=
  let k : Fin (irDim b L) := if h : i.val < 2 * irDim b L then ⟨i.val / 2, by omega⟩
    else ⟨(i.val - 2 * irDim b L) / 2, by have := i.isLt; omega⟩
  if i.val % 2 = 1 then nativeChiralityCharge ((irEquiv b L).symm k).2
    else (nativeChiralityCharge ((irEquiv b L).symm k).2)⁻¹

/-- The flavour charge automorphism of the native carrier. -/
@[expose] noncomputable def nativeChargeMap (b L : ℝ) : Alg (irDim b L) →ₐ[ℂ] Alg (irDim b L) :=
  torus (nativeChargeWeight b L)

private theorem nativeChargeWeight_eq (b L : ℝ) :
    nativeChargeWeight b L = chargeWeight (modeWeight b L) := rfl

private theorem modeWeight_ne_zero (b L : ℝ) (a : Fin (irDim b L)) : modeWeight b L a ≠ 0 :=
  chiralityWeight_ne_zero _

theorem nativeChargeMap_phiMode (b L : ℝ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    nativeChargeMap b L (phiMode b L p n w) =
      (if p then nativeChiralityCharge w else (nativeChiralityCharge w)⁻¹) •
        phiMode b L p n w := by
  rw [nativeChargeMap, nativeChargeWeight_eq]
  exact charge_phiMode b L p n w

theorem nativeChargeMap_partialWick (b L : ℝ) (C : Fin (irDim b L) → ℂ) (X : Alg (irDim b L)) :
    nativeChargeMap b L (partialWick C X) = partialWick C (nativeChargeMap b L X) := by
  rw [nativeChargeMap, nativeChargeWeight_eq]
  exact charge_partialWick _ (modeWeight_ne_zero b L) C X

theorem nativeChargeMap_substitute (b L : ℝ) (X : Alg (irDim b L)) :
    nativeChargeMap b L (substitute X) = substitute (nativeChargeMap b L X) := by
  rw [nativeChargeMap, nativeChargeWeight_eq]
  exact charge_substitute _ X

theorem nativeChargeMap_rescaleEven (b L : ℝ) (z : ℂ) (X : Alg (irDim b L)) :
    nativeChargeMap b L (rescaleEven z X) = rescaleEven z (nativeChargeMap b L X) := by
  rw [nativeChargeMap, nativeChargeWeight_eq]
  exact charge_rescale _ z X

theorem scalarPart_nativeChargeMap (b L : ℝ) (X : Alg (irDim b L)) :
    scalarPart (nativeChargeMap b L X) = scalarPart X := by
  rw [nativeChargeMap, nativeChargeWeight_eq]
  exact charge_scalar _ X

theorem nativeChargeMap_expTrunc (b L : ℝ) (X : Alg (irDim b L)) :
    nativeChargeMap b L (expTrunc X) = expTrunc (nativeChargeMap b L X) := by
  simp only [expTrunc, map_sum, map_pow, map_smul]

theorem nativeChargeMap_logNormalized (b L : ℝ) (X : Alg (irDim b L)) :
    nativeChargeMap b L (logNormalized X) = logNormalized (nativeChargeMap b L X) := by
  simp only [logNormalized, map_sum, map_pow, map_smul, map_sub, map_one,
    scalarPart_nativeChargeMap]

theorem nativeChargeMap_localQuadratic (b L : ℝ) (ν : ℤˣ → ℂ) (d : ℤˣ → ℂ × ℂ) :
    nativeChargeMap b L (localQuadratic b L ν d) = localQuadratic b L ν d := by
  rw [nativeChargeMap, nativeChargeWeight_eq]
  exact charge_quadratic b L ν d

theorem nativeChargeMap_shellInput (P : GMT20Parameters) (c L : ℝ) (z : ℂ) (V : Alg (irDim c L)) :
    nativeChargeMap c L (gmt20NativeShellInput P c L z V) =
      gmt20NativeShellInput P c L z (nativeChargeMap c L V) := by
  unfold gmt20NativeShellInput
  rw [nativeChargeMap_rescaleEven, map_sub, nativeChargeMap_localQuadratic]

theorem nativeChargeMap_gen_phi (b L : ℝ) (u : IRPair b L) (p : Bool) :
    nativeChargeMap b L (gen (phiIdx (irEquiv b L u) p)) =
      (if p then nativeChiralityCharge u.2 else (nativeChiralityCharge u.2)⁻¹) •
        gen (phiIdx (irEquiv b L u) p) := by
  rw [nativeChargeMap, nativeChargeWeight_eq, torus_gen, chargeWeight_phi]
  simp only [modeWeight, Equiv.symm_apply_apply]
  rfl

/-- The charge commutes with restricting the external field to a smaller carrier. -/
theorem nativeChargeMap_restrict (b c L : ℝ) (V : Alg (irDim b L)) :
    nativeChargeMap c L (gmt20NativeRestrictModes b c L V) =
      gmt20NativeRestrictModes b c L (nativeChargeMap b L V) := by
  classical
  change ((nativeChargeMap c L).comp (gmt20NativeRestrictModes b c L)) V =
    ((gmt20NativeRestrictModes b c L).comp (nativeChargeMap b L)) V
  apply congrArg (fun f : Alg (irDim b L) →ₐ[ℂ] Alg (irDim c L) => f V)
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (4 * irDim b L))).ext
  intro i
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
  change nativeChargeMap c L (gmt20NativeRestrictModes b c L (gen i)) =
    gmt20NativeRestrictModes b c L (nativeChargeMap b L (gen i))
  have hres (j : Fin (4 * irDim b L)) : gmt20NativeRestrictModes b c L (gen j) =
      ExteriorAlgebra.ι ℂ (nativeUVRestrictGen b c L (Pi.single j 1)) := by
    change ExteriorAlgebra.map (nativeUVRestrictGen b c L) (ExteriorAlgebra.ι ℂ (Pi.single j 1)) = _
    rw [ExteriorAlgebra.map_apply_ι]
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := gen_cases i
  · obtain ⟨u, rfl⟩ := (irEquiv b L).surjective a
    rw [nativeChargeMap_gen_phi, map_smul, hres, nativeUVRestrictGen_phi]
    by_cases hu : u.1.val ∈ irModes c L
    · rw [dite_eq_left hu]
      exact nativeChargeMap_gen_phi c L (⟨u.1.val, hu⟩, u.2) p
    · rw [dite_eq_right hu, map_zero, map_zero, smul_zero]
  · have hx : gmt20NativeRestrictModes b c L (gen (xiIdx a p)) = 0 := by
      rw [hres, nativeUVRestrictGen, single_eq_basisFun, Module.Basis.constr_basis, dite_eq_right]
      · exact map_zero _
      · change ¬ 2*irDim b L+2*a.val+(if p then 1 else 0) < 2*irDim b L
        omega
    rw [hx, map_zero, nativeChargeMap, torus_gen, map_smul, hx, smul_zero]

/-! ### Charge invariance of the native potential -/

theorem nativeChargeMap_uvVertex (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    nativeChargeMap (gmt20NativeUVRadius N) L (gmt20NativeUVVertex P χ v g L N) =
      gmt20NativeUVVertex P χ v g L N := by
  classical
  let b := gmt20NativeUVRadius N
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
  have hF (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) : nativeChargeMap b L (F p n w) =
      (if p then nativeChiralityCharge w else (nativeChiralityCharge w)⁻¹) • F p n w := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [F, h, ite_true, map_zero, smul_zero]
    · simp only [F, h, ite_false]
      exact nativeChargeMap_phiMode b L p n w
  have hm : nativeChiralityCharge (-1) = 1 := by norm_num [nativeChiralityCharge]
  let T (a d k : ℤ × ℤ) := v.fourier (adaptedMode L a - adaptedMode L d) •
    (F true a 1 * F false d 1 * F true k (-1) * F false (a - d + k) (-1))
  change nativeChargeMap b L ((g / (L : ℂ) ^ 6) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L,
      ∑ k ∈ irModes b L, T a d k) =
    (g / (L : ℂ) ^ 6) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L, T a d k
  simp only [T, map_smul, map_sum, map_mul, hF, Bool.false_eq_true, ite_true, ite_false,
    smul_mul_smul_comm, mul_inv_cancel₀ (nativeChiralityCharge_ne_zero _), hm, inv_one,
    one_smul]

theorem nativeChargeMap_uvWeight (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    nativeChargeMap c L (gmt20NativeUVWeight P χ c v g L N) = gmt20NativeUVWeight P χ c v g L N := by
  unfold gmt20NativeUVWeight
  dsimp only
  rw [nativeChargeMap_restrict, nativeChargeMap_partialWick, nativeChargeMap_expTrunc,
    nativeChargeMap_substitute, nativeChargeMap_uvVertex]

/-- A limit of coefficients of torus-invariant elements is fixed by the weight of the monomial. -/
private theorem limUnder_coeff_mul_prod_of_torus {m : ℕ} (lam : Fin (4 * m) → ℂ)
    (x : ℤ → Alg m) (hx : ∀ N, torus lam (x N) = x N) (S : Finset (Fin (4 * m))) :
    limUnder atTop (fun N => (basis m).repr (x N) S) * (∏ i ∈ S, lam i) =
      limUnder atTop (fun N => (basis m).repr (x N) S) := by
  by_cases h : ∏ i ∈ S, lam i = 1
  · rw [h, mul_one]
  · have h0 : (fun N => (basis m).repr (x N) S) = fun _ => 0 := by
      funext N
      have hr := repr_torus lam (x N) S
      rw [hx N] at hr
      have hz : (1 - ∏ i ∈ S, lam i) * (basis m).repr (x N) S = 0 := by
        rw [sub_mul, one_mul, ← hr, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm h))
    rw [h0, (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℤ))).limUnder_eq, zero_mul]

theorem nativeChargeMap_uvRestart (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) :
    nativeChargeMap c L (gmt20NativeUVRestart P χ c v g L) = gmt20NativeUVRestart P χ c v g L := by
  unfold gmt20NativeUVRestart
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, nativeChargeMap, torus_basis, smul_smul]
  congr 1
  exact limUnder_coeff_mul_prod_of_torus (nativeChargeWeight c L)
    (fun N => logNormalized (gmt20NativeUVWeight P χ c v g L N))
    (fun N => by
      change nativeChargeMap c L _ = _
      rw [nativeChargeMap_logNormalized, nativeChargeMap_uvWeight]) S

/-- The native potential is charge neutral at every scale and period. -/
theorem nativeChargeMap_nativePotential (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (j : ℕ) (L : ℝ) :
    nativeChargeMap c L (gmt20NativePotential P χ c v g j L) = gmt20NativePotential P χ c v g j L := by
  induction j with
  | zero => exact nativeChargeMap_uvRestart P χ c v g L
  | succ j ih =>
    dsimp only [gmt20NativePotential]
    rw [nativeChargeMap_logNormalized, nativeChargeMap_partialWick, nativeChargeMap_expTrunc,
      nativeChargeMap_substitute, nativeChargeMap_shellInput, ih]

/-! ### Commutation with the one-source transfer -/

/-- An algebra map that fixes scalar parts, commutes with the shell operations and fixes the
ordinary weight commutes with the one-source transfer built from them. -/
theorem algHom_comm_logInsertion_shell {m : ℕ} (Φ : Alg m →ₐ[ℂ] Alg m) (C : Fin m → ℂ)
    (W : Alg m) (a : ℂ) (hscalar : ∀ x, scalarPart (Φ x) = scalarPart x)
    (hwick : ∀ x, Φ (partialWick C x) = partialWick C (Φ x))
    (hsub : ∀ x, Φ (substitute x) = substitute (Φ x))
    (hres : ∀ x, Φ (rescaleEven a x) = rescaleEven a (Φ x)) (hW : Φ W = W) (x : Alg m) :
    Φ (logInsertionLinear (partialWick C W) (partialWick C (W * substitute (rescaleEven a x)))) =
      logInsertionLinear (partialWick C W)
        (partialWick C (W * substitute (rescaleEven a (Φ x)))) := by
  have key : ∀ y, Φ (y - algebraMap ℂ (Alg m) (scalarPart y)) =
      Φ y - algebraMap ℂ (Alg m) (scalarPart (Φ y)) := by
    intro y
    rw [map_sub, AlgHom.commutes, hscalar]
  rw [logInsertionLinear_apply, logInsertionLinear_apply]
  unfold gmt20NativeLogInsertion
  dsimp only
  rw [key]
  simp only [map_mul, map_smul, map_sum, map_pow, map_sub, map_one, hwick, hW, hsub, hres]

theorem nativeChargeMap_sourceTransfer (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (j : ℕ) (L : ℝ) (x : Alg (irDim c L)) :
    nativeChargeMap c L (nativeSourceTransfer P χ c v g j L x) =
      nativeSourceTransfer P χ c v g j L (nativeChargeMap c L x) := by
  simp only [nativeSourceTransfer, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply]
  apply algHom_comm_logInsertion_shell _ _ _ _ (scalarPart_nativeChargeMap c L)
    (nativeChargeMap_partialWick c L _) (nativeChargeMap_substitute c L)
    (nativeChargeMap_rescaleEven c L _)
  rw [nativeChargeMap_expTrunc, nativeChargeMap_substitute, nativeChargeMap_shellInput,
    nativeChargeMap_nativePotential]

/-- Positivity of the initial radius of the selected run. -/
theorem packet7InitialRadius_pos (D : AdaptedInfraredCutoffData) : 0 < packet7InitialRadius D := by
  have hs : 0 < packet7InitialRadius D / 2 := (packet7C3_selectedTopCarrier D).1
  linarith

private theorem quarterTurn_shellCovariance (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c)
    (hL : 0 < L) (j : ℕ) (z : ℂ) (x : Alg (irDim c L)) :
    packet7C3QuarterTurnMap hc hL (partialWick (P.shellCovariance c L j z) x) =
      partialWick (P.shellCovariance c L j z) (packet7C3QuarterTurnMap hc hL x) := by
  let e := packet7C3ModeRelabel referenceDensityQuarterTurnEquiv
    (packet7C3QuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ)
  let ω (i : Fin (irDim c L)) := Complex.I * ((((irEquiv c L).symm i).2 : ℤ) : ℂ)
  let C := P.shellCovariance c L j z
  have hC : ∀ i, C i = ω i * C (e i) := by
    intro i
    obtain ⟨⟨n,w⟩,rfl⟩ := (irEquiv c L).surjective i
    rw [show e (irEquiv c L (n,w)) = irEquiv c L
      (⟨referenceDensityQuarterTurn n.val, (packet7C3QuarterTurn_mem_irModes hc hL n.val).2 n.property⟩,w)
      from packet7C3ModeRelabel_apply _ _ _ _ _]
    simp only [C, ω, Equiv.symm_apply_apply,
      packet7C3ShellCovariance_quarterTurn P hc hL j z n.property w, ← mul_assoc,
      mul_inv_cancel₀ (quarterTurn_phase_ne_zero w), one_mul]
  unfold packet7C3QuarterTurnMap
  exact phaseModeMap_partialWick_of_covariance e ω C C hC x

private theorem quarterTurn_scalarPart {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (x : Alg (irDim c L)) :
    scalarPart (packet7C3QuarterTurnMap hc hL x) = scalarPart x := by
  unfold packet7C3QuarterTurnMap
  exact phaseModeMap_scalarPart _ _ x

private theorem quarterTurn_substitute {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (x : Alg (irDim c L)) :
    packet7C3QuarterTurnMap hc hL (substitute x) = substitute (packet7C3QuarterTurnMap hc hL x) := by
  unfold packet7C3QuarterTurnMap
  exact phaseModeMap_substitute _ _ x

private theorem quarterTurn_rescaleEven {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (a : ℂ)
    (x : Alg (irDim c L)) :
    packet7C3QuarterTurnMap hc hL (rescaleEven a x) = rescaleEven a (packet7C3QuarterTurnMap hc hL x) := by
  unfold packet7C3QuarterTurnMap
  exact phaseModeMap_rescaleEven _ _ a x

private theorem quarterTurn_expTrunc {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (x : Alg (irDim c L)) :
    packet7C3QuarterTurnMap hc hL (expTrunc x) = expTrunc (packet7C3QuarterTurnMap hc hL x) := by
  unfold packet7C3QuarterTurnMap
  exact phaseModeMap_expTrunc _ _ x

private theorem quarterTurn_shellInput (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (z : ℂ) (V : Alg (irDim c L)) :
    packet7C3QuarterTurnMap hc hL (gmt20NativeShellInput P c L z V) =
      gmt20NativeShellInput P c L z (packet7C3QuarterTurnMap hc hL V) := by
  unfold gmt20NativeShellInput
  dsimp only
  rw [quarterTurn_rescaleEven, map_sub, quarterTurn_kinetic P hc hL z]

/-- The selected native one-source transfer commutes with the quarter-turn on the disc where the
quarter-turn invariance of the native potential holds. -/
theorem nativeReceivingTransfer_quarterTurn (D : AdaptedInfraredCutoffData) :
    ∃ γ > 0, ∀ g : ℂ, ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ (j : ℕ) (x : Alg (irDim (packet7InitialRadius D) L)),
          packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL
              (nativeReceivingTransfer D g L j x) =
            nativeReceivingTransfer D g L j
              (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL x) := by
  obtain ⟨γ, hγ, H⟩ := packet7C3NativePotential_quarterTurn D
  refine ⟨γ, hγ, fun g hg L hL hcL j x => ?_⟩
  have hc := packet7InitialRadius_pos D
  have hV := H g hg L hL hcL j
  simp only [nativeReceivingTransfer, nativeSourceTransfer, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  apply algHom_comm_logInsertion_shell _ _ _ _ (quarterTurn_scalarPart hc hL)
    (quarterTurn_shellCovariance _ hc hL _ _) (quarterTurn_substitute hc hL)
    (quarterTurn_rescaleEven hc hL _)
  rw [quarterTurn_expTrunc, quarterTurn_substitute, quarterTurn_shellInput]
  exact congrArg (fun V => expTrunc (substitute (gmt20NativeShellInput _ _ L _ V))) hV

/-! ### The unit density and the birth-column iterates -/

theorem nativeChargeMap_sourceUnit (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) :
    nativeChargeMap (packet7InitialRadius D) L (nativeSourceUnit D g w L j) =
      nativeSourceUnit D g w L j := by
  unfold nativeSourceUnit
  rw [map_smul, nativeChargeMap_localQuadratic]

/-- The unit density of chirality `w` is a quarter-turn eigenvector with eigenvalue `iw`. -/
theorem quarterTurn_sourceUnit (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ}
    (hL : 0 < L) (j : ℕ) :
    packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (nativeSourceUnit D g w L j) =
      (Complex.I * ((w : ℤ) : ℂ)) • nativeSourceUnit D g w L j := by
  have hc := packet7InitialRadius_pos D
  let Q := packet7C3QuarterTurnMap hc hL
  let T (n : ℤ × ℤ) (w' : ℤˣ) : Alg (irDim (packet7InitialRadius D) L) :=
    (if w' = w then (1 : ℂ) else 0) • (phiMode (packet7InitialRadius D) L true n w' * phiMode (packet7InitialRadius D) L false n w')
  have hQ (n : ℤ × ℤ) (w' : ℤˣ) :
      Q (T n w') = (Complex.I * ((w : ℤ) : ℂ)) • T (referenceDensityQuarterTurn n) w' := by
    simp only [Q, T, map_smul, map_mul, packet7C3QuarterTurnMap_phiMode, ite_true,
      Bool.false_eq_true, ite_false, one_smul, smul_mul_assoc, smul_smul]
    by_cases hw : w' = w
    · subst hw; simp only [ite_true, mul_one, one_mul]
    · simp only [hw, ite_false, mul_zero, zero_mul, zero_smul]
  have hunit : nativeSourceUnit D g w L j =
      nativeDivisor D g j • ((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ irModes (packet7InitialRadius D) L, ∑ w' : ℤˣ, T n w' := by
    unfold nativeSourceUnit localQuadratic
    simp only [T, mul_zero, add_zero]
  rw [hunit]
  change Q _ = _
  simp only [map_smul, map_sum, hQ, ← Finset.smul_sum]
  rw [packet7C3QuarterTurn_sum_modes hc hL (fun n => ∑ w' : ℤˣ, T n w'), smul_smul, smul_smul,
    smul_smul, smul_smul]
  congr 1
  ring

/-- A linear map with an eigenvector unit commuting with each transfer preserves the eigenline
of every trimmed step. -/
theorem trimSourceTransfer_eigen {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : ℕ → E →ₗ[ℂ] E) (read : ℕ → E →ₗ[ℂ] ℂ) (unit : ℕ → E) (Φ : E →ₗ[ℂ] E) (μ : ℂ)
    (hT : ∀ j x, Φ (T j x) = T j (Φ x)) (hunit : ∀ j, Φ (unit j) = μ • unit j) (j : ℕ) {x : E}
    (hx : Φ x = μ • x) :
    Φ (trimSourceTransfer T read unit j x) = μ • trimSourceTransfer T read unit j x := by
  simp only [trimSourceTransfer, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, map_sub, map_smul, hT, hx, hunit, smul_sub]
  rw [smul_comm]

theorem sourceRemainderEvolution_eigen {E : Type*} [AddCommGroup E] [Module ℂ E]
    (R : ℕ → E →ₗ[ℂ] E) (Φ : E →ₗ[ℂ] E) (μ : ℂ)
    (hR : ∀ j x, Φ x = μ • x → Φ (R j x) = μ • R j x) (birth : ℕ) :
    ∀ (j : ℕ) {x : E}, Φ x = μ • x →
      Φ (sourceRemainderEvolution R birth j x) = μ • sourceRemainderEvolution R birth j x := by
  intro j
  induction j with
  | zero => intro x hx; simpa [sourceRemainderEvolution] using hx
  | succ j ih =>
    intro x hx
    simp only [sourceRemainderEvolution]
    split
    · exact hR j _ (ih hx)
    · simpa using hx

/-- The trimmed iterate that enters a birth column. -/
@[expose] noncomputable def nativeBirthIterate (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L : ℝ) (j t : ℕ) : Alg (irDim (packet7InitialRadius D) L) :=
  sourceRemainderEvolution (nativeReceivingRemainder D g w L) (t + 1) j
    (nativeReceivingRemainder D g w L t (nativeSourceUnit D g w L t))

theorem nativeBirthColumn_eq_read_iterate (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L : ℝ) {j t : ℕ} (htj : t ≠ j) :
    nativeBirthColumn D g w L j t =
      nativeOutgoingProbe D g w L (j + 1) (nativeReceivingTransfer D g L j
        (nativeBirthIterate D g w L j t)) := by
  simp only [nativeBirthColumn, nativeBirthIterate, htj, ↓reduceIte]

/-- Every birth-column iterate is charge neutral. -/
theorem nativeChargeMap_birthIterate (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j t : ℕ) :
    nativeChargeMap (packet7InitialRadius D) L (nativeBirthIterate D g w L j t) =
      nativeBirthIterate D g w L j t := by
  let Φ := (nativeChargeMap (packet7InitialRadius D) L).toLinearMap
  have hT : ∀ k x, Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) := by
    intro k x
    simp only [Φ, AlgHom.toLinearMap_apply]
    exact nativeChargeMap_sourceTransfer (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g k L x
  have hunit : ∀ k, Φ (nativeSourceUnit D g w L k) = (1 : ℂ) • nativeSourceUnit D g w L k :=
    fun k => by
      simp only [Φ, AlgHom.toLinearMap_apply, one_smul]
      exact nativeChargeMap_sourceUnit D g w L k
  have hR : ∀ k x, Φ x = (1 : ℂ) • x → Φ (nativeReceivingRemainder D g w L k x) =
      (1 : ℂ) • nativeReceivingRemainder D g w L k x :=
    fun k x hx => trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ 1 hT hunit k hx
  have h := sourceRemainderEvolution_eigen (nativeReceivingRemainder D g w L) Φ 1 hR (t + 1) j
    (hR t _ (hunit t))
  simp only [Φ, AlgHom.toLinearMap_apply, one_smul] at h
  exact h

/-- On the disc, every birth-column iterate is a quarter-turn eigenvector with the
eigenvalue `iw` of the unit density. -/
theorem quarterTurn_birthIterate (D : AdaptedInfraredCutoffData) :
    ∃ γ > 0, ∀ g : ℂ, ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (w : ℤˣ) (L : ℝ) (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L → ∀ j t : ℕ,
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (nativeBirthIterate D g w L j t) =
          (Complex.I * ((w : ℤ) : ℂ)) • nativeBirthIterate D g w L j t := by
  obtain ⟨γ, hγ, H⟩ := nativeReceivingTransfer_quarterTurn D
  refine ⟨γ, hγ, fun g hg w L hL hcL j t => ?_⟩
  let Φ := (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL).toLinearMap
  let μ := Complex.I * ((w : ℤ) : ℂ)
  have hT : ∀ k x, Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) :=
    fun k x => by
      simp only [Φ, AlgHom.toLinearMap_apply]
      exact H g hg L hL hcL k x
  have hunit : ∀ k, Φ (nativeSourceUnit D g w L k) = μ • nativeSourceUnit D g w L k :=
    fun k => by
      simp only [Φ, AlgHom.toLinearMap_apply]
      exact quarterTurn_sourceUnit D g w hL k
  have hR : ∀ k x, Φ x = μ • x → Φ (nativeReceivingRemainder D g w L k x) =
      μ • nativeReceivingRemainder D g w L k x :=
    fun k x hx => trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ μ hT hunit k hx
  have h := sourceRemainderEvolution_eigen (nativeReceivingRemainder D g w L) Φ μ hR (t + 1) j
    (hR t _ (hunit t))
  simp only [Φ, AlgHom.toLinearMap_apply] at h
  exact h

/-! ### Consequences for the contact sectors -/

/-- A charge-invariant element has no coefficient on a charged monomial. -/
theorem repr_eq_zero_of_nativeChargeMap_eq {b L : ℝ} {y : Alg (irDim b L)}
    (hy : nativeChargeMap b L y = y) (S : Finset (Fin (4 * irDim b L)))
    (hS : ∏ i ∈ S, nativeChargeWeight b L i ≠ 1) : (basis _).repr y S = 0 := by
  have hr := repr_torus (nativeChargeWeight b L) y S
  change (basis _).repr (nativeChargeMap b L y) S = _ at hr
  rw [hy] at hr
  have hz : (1 - ∏ i ∈ S, nativeChargeWeight b L i) * (basis _).repr y S = 0 := by
    rw [sub_mul, one_mul, ← hr, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hS))

/-- The mixed-flavour bilinears `φ^-_{a} φ^+_{a'}` with different chiralities carry a nontrivial
charge, so a charge-invariant element has no such coefficient. -/
theorem repr_mixedPair_eq_zero_of_nativeChargeMap_eq {b L : ℝ} {y : Alg (irDim b L)}
    (hy : nativeChargeMap b L y = y) (a a' : IRPair b L) (h : a.2 ≠ a'.2) :
    (basis _).repr y {phiIdx (irEquiv b L a) false, phiIdx (irEquiv b L a') true} = 0 := by
  apply repr_eq_zero_of_nativeChargeMap_eq hy
  have hne : phiIdx (irEquiv b L a) false ≠ phiIdx (irEquiv b L a') true := by
    intro he
    have := congrArg Fin.val he
    simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] at this
    omega
  rw [Finset.prod_pair hne, nativeChargeWeight_eq, chargeWeight_phi, chargeWeight_phi]
  simp only [modeWeight, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, ite_true,
    chiralityWeight]
  rcases Int.units_eq_one_or a.2 with ha | ha <;> rcases Int.units_eq_one_or a'.2 with ha' | ha'
  · exact absurd (ha.trans ha'.symm) h
  · rw [ha, ha']; norm_num
  · rw [ha, ha']; norm_num
  · exact absurd (ha.trans ha'.symm) h

private theorem twoPointKernel_smul {c L : ℝ} (a : ℂ) (V : Alg (irDim c L)) (n : ℤ × ℤ)
    (w : ℤˣ) : twoPointKernel c L (a • V) n w = a * twoPointKernel c L V n w := by
  unfold twoPointKernel pairCoeff
  split
  · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  · rw [mul_zero]

/-- In the quarter-turn eigenspace of the unit density of chirality `w`, the four-mode local
value of the opposite diagonal density vanishes at every finite period. -/
theorem finiteLocalValues_nu_neg_eq_zero_of_quarterTurn {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (w : ℤˣ) {y : Alg (irDim c L)}
    (hy : packet7C3QuarterTurnMap hc hL y = (Complex.I * ((w : ℤ) : ℂ)) • y) :
    (finiteLocalValues c L y).nu (-w) = 0 := by
  let K (n : ℤ × ℤ) := twoPointKernel c L y n (-w)
  have hw : Complex.I * ((w : ℤ) : ℂ) ≠ 0 := quarterTurn_phase_ne_zero w
  have hR (n : ℤ × ℤ) : K (referenceDensityQuarterTurn n) = -K n := by
    have h := packet7C3QuarterTurnMap_twoPointKernel hc hL y n (-w)
    rw [hy, twoPointKernel_smul] at h
    have h' : (Complex.I * ((w : ℤ) : ℂ)) * (K (referenceDensityQuarterTurn n) + K n) = 0 := by
      have hneg : (((-w : ℤˣ) : ℤ) : ℂ) = -((w : ℤ) : ℂ) := by push_cast; ring
      rw [hneg] at h
      simp only [K]
      linear_combination h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h').resolve_left hw)
  have h1 : referenceDensityQuarterTurn (0, 0) = (-1, 0) := by
    simp [referenceDensityQuarterTurn]
  have h2 : referenceDensityQuarterTurn (-1, 0) = (-1, -1) := by
    simp [referenceDensityQuarterTurn]
  have h3 : referenceDensityQuarterTurn (-1, -1) = (0, -1) := by
    simp [referenceDensityQuarterTurn]
  have e1 := hR (0, 0)
  have e2 := hR (-1, 0)
  have e3 := hR (-1, -1)
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  change (K (0, 0) + K (-1, 0) + K (0, -1) + K (-1, -1)) / 4 = 0
  rw [e3, e2, e1]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
