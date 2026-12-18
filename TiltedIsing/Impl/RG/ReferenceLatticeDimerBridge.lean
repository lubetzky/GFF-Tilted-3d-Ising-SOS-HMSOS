-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
public import TiltedIsing.Impl.RG.ReferenceLatticeInteractingBridge
import Mathlib.Tactic

/-!
# The reference model of a dimer family: the bridge without a sign premise
 For a dimer family with adapted infrared data `D`
(`AdaptedInfraredCutoffData`), the reference model is the lattice model of
`ReferenceLatticeTorusSetup.lean` with

* the SAME admissible profile as the dimer family, `χ_D = D.shell.referenceLatticeProfile`
 (the adapted cutoff `χ(Aq/s_j)` of §5.4.1 [`sec:infrared-scales`], identified with [GMT20, Eq. (6.6)]);
* the adapted matrix of the ORIENTED datum, `A_D = referenceLatticeOrientedMatrix D`, which has
 `det A_D > 0` for every `D` (`referenceLatticeOriented_det_pos`, with "label the zeros so that `Δ = det A > 0`", §5.4.1 [`sec:infrared-scales`]);
* the adapted torus `ℝ² / c A_D^{-T}Pℤ²`, `c = s_j 2^{-N}`, `s_j = d_* 2^{-j}`, over the dimer torus
 `ℝ² / Pℤ²` (`referenceLatticeDimerPeriodMatrix`).

The bridge theorems of `ReferenceLatticeGMT20Bridge.lean` and
`ReferenceLatticeInteractingBridge.lean` then hold for every `D`, with no premise on the sign of
`det A`; the source's adapted cutoff `χ(Aq/s_j)` and the source's linear dispersions `L_ω` are
GMT20's cutoff and symbols built from `A_D`, the latter with the chirality labels given by the
orientation (`referenceLatticeDimerChirality`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### The source's objects in GMT20's form, for every `D` -/

/-- **The source's adapted cutoff is GMT20's cutoff, for every `D` (§5.4.1 [`sec:infrared-scales`]).**
`χ(Aq/s_j) = χ̄_{-j}(q)` for GMT20's cutoff built from the oriented matrix `A_D` (`det A_D > 0`)
and the source profile `χ̄(r) = χ(√Δ r/d_*)`. No sign premise. -/
theorem adaptedInfraredCutoff_eq_referenceLatticeGMT20Cutoff_oriented
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredCutoff D j q =
      referenceLatticeGMT20Cutoff (referenceLatticeOrientedMatrix D)
        (referenceLatticeGMT20Profile (referenceLatticeOrientedMatrix D) D.shell.chi
          D.shell.dStar.1) (-(j : ℤ)) q := by
  rw [← adaptedInfraredCutoff_referenceLatticeOriented,
    adaptedInfraredCutoff_eq_referenceLatticeGMT20Cutoff (referenceLatticeOriented D)
      (referenceLatticeOriented_det_pos D) j q,
    referenceLatticeOriented_shell_chi, referenceLatticeOriented_shell_dStar]
  rfl

/-- The GMT20 chirality carried by the source flavor `flavor` after orientation. -/
noncomputable def referenceLatticeDimerChirality (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) : Bool :=
  referenceLatticeFlavorChirality (referenceLatticeOrientedFlavor D flavor)

/-- The two source flavors carry the two different chiralities. -/
theorem referenceLatticeDimerChirality_injective (D : AdaptedInfraredCutoffData) :
    Function.Injective (referenceLatticeDimerChirality D) := by
  intro f g h
  unfold referenceLatticeDimerChirality referenceLatticeOrientedFlavor
    referenceLatticeFlavorChirality at h
  split_ifs at h <;> fin_cases f <;> fin_cases g <;> simp_all

/-- **The source's linear dispersions are GMT20's symbols, for every `D` (§5.4.1 [`sec:infrared-scales`]).**
`L_flavor = D̄_ω` built from the oriented matrix, with `ω = referenceLatticeDimerChirality D
flavor`. No sign premise. -/
theorem linearDispersion_eq_referenceLatticeGMT20Dispersion_oriented
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) (q : ℝ × ℝ) :
    linearDispersion D.shell flavor q =
      referenceLatticeGMT20Dispersion (referenceLatticeOrientedMatrix D)
        (referenceLatticeDimerChirality D flavor) q := by
  have h := linearDispersion_referenceLatticeOriented D (referenceLatticeOrientedFlavor D flavor) q
  rw [referenceLatticeOrientedFlavor_involutive] at h
  rw [← h]
  exact linearDispersion_eq_referenceLatticeGMT20Dispersion (referenceLatticeOriented D) _ q

/-! ### The reference model of a dimer family -/

/-- The admissible profile of the dimer family, used on both sides. -/
noncomputable abbrev referenceLatticeDimerProfile (D : AdaptedInfraredCutoffData) :
    ReferenceLatticeProfile :=
  D.shell.referenceLatticeProfile

/-- The period matrix `c A_D^{-T} P`, `c = d_* 2^{-j} 2^{-N}`, of the adapted torus over the dimer
torus `ℝ² / Pℤ²`. -/
noncomputable def referenceLatticeDimerPeriodMatrix (D : AdaptedInfraredCutoffData)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (j : ℤ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  referenceLatticeAdaptedPeriodMatrix (referenceLatticeOrientedMatrix D) P
    (referenceLatticeAdaptedScale D.shell.dStar.1 j N)

theorem referenceLatticeDimerPeriodMatrix_det_ne_zero (D : AdaptedInfraredCutoffData)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0) (j : ℤ) (N : ℕ) :
    (referenceLatticeDimerPeriodMatrix D P j N).det ≠ 0 :=
  referenceLatticeAdaptedPeriodMatrix_det_ne_zero (referenceLatticeOriented_det_pos D).ne' hP
    (referenceLatticeAdaptedScale_pos D.shell.dStar.2 j N).ne'

/-- The reference carrier datum of the dimer family `D` on the adapted torus over `ℝ² / Pℤ²`, at
infrared scale `j` and ultraviolet index `N`. -/
noncomputable def referenceLatticeDimerDatum (D : AdaptedInfraredCutoffData)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0) (j : ℤ) (N : ℕ) :
    ReferenceLatticeCarrierDatum :=
  referenceLatticeDatum (referenceLatticeDimerProfile D) (referenceLatticeDimerPeriodMatrix D P j N)
    (referenceLatticeDimerPeriodMatrix_det_ne_zero D hP j N) N

/-- GMT20's reference datum on the dimer torus `ℝ² / Pℤ²` for the dimer family `D`: matrix `A_D`,
the profile of `D`, initial scale `d_*`. -/
noncomputable def referenceLatticeDimerGMT20Datum (D : AdaptedInfraredCutoffData)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0) (j : ℤ) : ReferenceLatticeCarrierDatum :=
  referenceLatticeGMT20Datum (referenceLatticeDimerProfile D) (referenceLatticeOrientedMatrix D) P
    (referenceLatticeOriented_det_pos D) hP D.shell.dStar.1 D.shell.dStar.2 j

/-! ### The dimer-family bridge (§5.4.1 [`sec:infrared-scales`])

Source, §5.4.1 [`sec:infrared-scales`]: "write `χ_j(q) = χ(Aq/s_j)` … To identify this cutoff with
[GMT20, Eq. (6.6)], label the zeros so that `Δ = det A > 0`. Their matrix then satisfies
`|𝓜⁻¹q| = |Aq|/√Δ`, so we take their scalar profile to be `χ̄(r) = χ(√Δ r/s_0)`."

* `referenceLatticeDimerCutoff_eq_adaptedInfraredCutoff (D) (P) (j: ℕ) (N) (k)`: the cutoff of the
 reference model of `D` at mode `k` equals the source's adapted cutoff `χ(Aq_k/s_j)` of the dimer
 family at the dimer-torus momentum `q_k = 2πP^{-T}(k+½)`, with the SAME `χ`.
* `referenceLatticeDimerGMT20Datum_multiplier (D) (P) (hP) (j: ℕ) (flavor) (k)`: GMT20's
 covariance multiplier of chirality `referenceLatticeDimerChirality D flavor` at `k` is
 `χ(Aq_k/s_j) / L_flavor(q_k)`, the source's flavor-`flavor` reference symbol.
* `referenceLatticeDimerDatum_eq_gmt20 (D) (P) (hP) (j) (N)`: the reference datum equals GMT20's
 datum rescaled by volume factor `c²/Δ`, multiplier factor `cθ_ω`, positions `x' = c⁻¹A_Dᵀx`.
* `referenceLatticeDimerPartition_eq_gmt20 (D) (P) (hP) (j) (N) (g) (vHat) (J)`: the interacting
 partition functionals agree at coupling `Δ g`, sources rescaled by `θ_ω Δ / c`.

Quantifiers: `∀ D, ∀ P` with `det P ≠ 0`, `∀ j N`, all universal; no existential constants.
Premises: `hP: P.det ≠ 0` (`Γ = Pℤ²` is a full-rank period lattice). NO premise on `det A`: the
orientation is built (`referenceLatticeOriented`), and the profile is `D`'s own (`χ_D`). The
constants `Δ = det A_D` and `c = d_* 2^{-j} 2^{-N}` depend only on `D`, `j`, `N`.
-/

/-- **One and the same cutoff on the two sides (§5.4.1 [`sec:infrared-scales`]), for every dimer family.** The radial
cutoff of the reference model of `D` at mode `k` and ultraviolet index `N` is the source's adapted
cutoff `χ(Aq_k/s_j)` of `D` at the dimer-torus momentum `q_k`. -/
theorem referenceLatticeDimerCutoff_eq_adaptedInfraredCutoff (D : AdaptedInfraredCutoffData)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0) (j : ℕ) (N : ℕ) (k : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier (referenceLatticeDimerProfile D)
        (referenceLatticeDimerPeriodMatrix D P (j : ℤ) N) N k =
      adaptedInfraredCutoff D j (referenceLatticeModeMomentum P k) := by
  rw [referenceLatticeDimerPeriodMatrix,
    referenceLatticeCutoffMultiplier_adapted (referenceLatticeDimerProfile D)
      (referenceLatticeOriented_det_pos D) hP D.shell.dStar.2 (j : ℤ) N k,
    adaptedInfraredCutoff_eq_referenceLatticeGMT20Cutoff_oriented]
  rfl

/-- **GMT20's covariance multiplier is the source's reference symbol, for every `D`.** At
chirality `referenceLatticeDimerChirality D flavor`, GMT20's dimer-torus multiplier at mode `k` is
`χ(Aq_k/s_j) / L_flavor(q_k)`. -/
theorem referenceLatticeDimerGMT20Datum_multiplier (D : AdaptedInfraredCutoffData)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0) (j : ℕ) (flavor : Fin 2)
    (k : ReferenceLatticeCarrierMode (referenceLatticeDimerGMT20Datum D P hP (j : ℤ))) :
    (referenceLatticeDimerGMT20Datum D P hP (j : ℤ)).multiplier
        (referenceLatticeDimerChirality D flavor) k =
      (adaptedInfraredCutoff D j (referenceLatticeModeMomentum P k.1) : ℂ) /
        linearDispersion D.shell flavor (referenceLatticeModeMomentum P k.1) := by
  rw [linearDispersion_eq_referenceLatticeGMT20Dispersion_oriented,
    adaptedInfraredCutoff_eq_referenceLatticeGMT20Cutoff_oriented]
  rfl

/-- **The bridge for every dimer family (§5.4.1 [`sec:infrared-scales`]).** The reference datum of `D` equals GMT20's
dimer-torus datum of `D` after the explicit normalization. -/
theorem referenceLatticeDimerDatum_eq_gmt20 (D : AdaptedInfraredCutoffData)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0) (j : ℤ) (N : ℕ) :
    referenceLatticeDimerDatum D P hP j N =
      referenceLatticeCarrierRescale (referenceLatticeDimerGMT20Datum D P hP j)
        (((referenceLatticeAdaptedScale D.shell.dStar.1 j N ^ 2 /
          (referenceLatticeOrientedMatrix D).det : ℝ) : ℂ))
        (fun ω => (referenceLatticeAdaptedScale D.shell.dStar.1 j N : ℂ) *
          referenceLatticeGMT20ChiralPhase ω)
        (fun x => (referenceLatticeAdaptedScale D.shell.dStar.1 j N)⁻¹ •
          referenceLatticeMatrixApply (referenceLatticeOrientedMatrix D).transpose x)
        (Complex.ofReal_ne_zero.mpr (div_ne_zero
          (pow_ne_zero 2 (referenceLatticeAdaptedScale_pos D.shell.dStar.2 j N).ne')
          (referenceLatticeOriented_det_pos D).ne'))
        (fun ω => mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (referenceLatticeAdaptedScale_pos D.shell.dStar.2 j N).ne')
          (referenceLatticeGMT20ChiralPhase_ne_zero ω)) :=
  referenceLatticeDatum_adapted_eq_gmt20 (referenceLatticeDimerProfile D)
    (referenceLatticeOriented_det_pos D) hP D.shell.dStar.2 j N
    (referenceLatticeDimerPeriodMatrix_det_ne_zero D hP j N)

/-- **The interacting bridge for every dimer family.** The interacting reference partition
functional of `D` equals GMT20's interacting partition functional of `D` at coupling `Δ g`, with
the source of chirality `ω` multiplied by `θ_ω Δ / c`; `Δ = det A_D > 0` and
`c = d_* 2^{-j} 2^{-N}`. -/
theorem referenceLatticeDimerPartition_eq_gmt20 (D : AdaptedInfraredCutoffData)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0) (j : ℤ) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceLatticeCarrierPartition (referenceLatticeDimerDatum D P hP j N) g vHat J =
      referenceLatticeCarrierPartition (referenceLatticeDimerGMT20Datum D P hP j)
        (((referenceLatticeOrientedMatrix D).det : ℂ) * g) vHat
        (referenceLatticeSourceScale
          (fun ω => (((referenceLatticeOrientedMatrix D).det /
            referenceLatticeAdaptedScale D.shell.dStar.1 j N : ℝ) : ℂ) *
            referenceLatticeGMT20ChiralPhase ω)
          (referenceLatticeBridgeSourceFactor_ne_zero (referenceLatticeOriented_det_pos D)
            (referenceLatticeAdaptedScale_pos D.shell.dStar.2 j N)) J) :=
  referenceLatticeTorusPartition_adapted_eq_gmt20 (referenceLatticeDimerProfile D)
    (referenceLatticeOriented_det_pos D) hP D.shell.dStar.2 j N
    (referenceLatticeDimerPeriodMatrix_det_ne_zero D hP j N) g vHat J

/-- The honeycomb dimer family and its reference model carry the honeycomb profile. -/
theorem referenceLatticeDimerProfile_chi (D : AdaptedInfraredCutoffData) :
    (referenceLatticeDimerProfile D).chi = D.shell.chi := rfl

end TiltedIsing.Impl.RG
