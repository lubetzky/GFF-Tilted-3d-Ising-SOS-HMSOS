-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedRepresentation
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

private theorem coord_rootedJetWord_eq_zero_of_degree_ne (D : AdaptedInfraredCutoffData) (L : ℝ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u.card ≠ f) :
    (basis _).coord u (rootedJetWord D L β dirs U) = 0 := by
  classical
  simp only [rootedJetWord, map_sum, map_smul, coord_basis, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hZero (y : Slots f m) :
      nativeOrdinaryLabelledRetainedRead (packet7InitialRadius D) L
        ((packet7InitialRadius D / 2)*L)
        (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        ((basis _).coord u) β (fun i => (dirs i).map ![(1,0),(0,1)]) (y ∘ Sum.inl) = 0 :=
    coord_wedge_eq_zero_of_card_ne _ u (2*irDim (packet7InitialRadius D) L) (by omega) hu
  simp only [hZero, VectorMeasure.integral_zero]

/-- The receiving projection of a represented insertion has only even
coordinates, since each individual rooted word has even degree. -/
theorem rootedWardRepresented_repr_odd_zero
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hT : 0 < (packet7InitialRadius D / 2)*L)
    (κ ρ : ℝ) (j : ℕ) (x : Field D L) (a : ℝ≥0∞)
    (hx : RootedWardRepresented D L hT κ ρ j x a)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : ¬ Even u.card) :
    (basis _).repr (nativeReceivingLowModeProjection (packet7InitialRadius D) L j x) u = 0 := by
  obtain ⟨-, I, U, -, hRead, -⟩ := hx
  have hCoord (i : I) :
      (basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius D) L j
        (rootedJetWord D L (U i).colors (U i).directions (U i).coefficient)) = 0 := by
    have hf : u.card ≠ (U i).fields := fun h => hu (h ▸ (U i).even)
    rw [nativeReceivingLowModeProjection_eq, Module.Basis.coord_apply, repr_torus,
      ← Module.Basis.coord_apply, coord_rootedJetWord_eq_zero_of_degree_ne D L _ _ _ u hf, mul_zero]
  change (basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius D) L j x) = 0
  exact (hRead u).unique (hasSum_zero.congr_fun hCoord)

/-- The scalar in the signed readout is invariant under a change of
representatives of the three receiving masks. -/
theorem read_scalar_eq_of_receivingMask (D : AdaptedInfraredCutoffData) (g L : ℝ) (b : Bool) (j : ℕ)
    (x y z x' y' z' : Field D L) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    Q x = Q x' → Q y = Q y' → Q z = Q z' →
    scalarPart (read D g L b j x y z) = scalarPart (read D g L b j x' y' z') := by
  intro c Q hx hy hz
  have hs (Z : Field D L) : scalarPart (Q Z) = scalarPart Z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      scalarPart_torus (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) Z
  exact (hs _).symm.trans ((congrArg scalarPart
    (read_eq_of_receivingMask D g L b j x y z x' y' z' hx hy hz)).trans (hs _))

private theorem receivingMask_idempotent (c L : ℝ) (j : ℕ) (x : Alg (irDim c L)) :
    nativeReceivingLowModeProjection c L j (nativeReceivingLowModeProjection c L j x) =
      nativeReceivingLowModeProjection c L j x := by
  simp only [nativeReceivingLowModeProjection_eq]
  exact torus_apply_idempotent _ (fun i => by split_ifs <;> simp) x

private theorem ward_read_step_of_masked_decomposition
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) (x y z : Field D L) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    (scalarPart (read D g L true j (Q x) (Q y) (Q z)) =
      scalarPart (read D g L false j (Q x) (Q y) (Q z)) +
      scalarPart (read D g L true (j+1) (nativeReceivingTransfer D g L j (Q x))
        (nativeReceivingTransfer D g L j (Q y)) (advance D g L j (Q x) (Q y) (Q z)))) →
    scalarPart (read D g L true j x y z) = scalarPart (read D g L false j x y z) +
      scalarPart (read D g L true (j+1) (nativeReceivingTransfer D g L j x)
        (nativeReceivingTransfer D g L j y) (advance D g L j x y z)) := by
  intro c Q hStep
  let Q' := nativeReceivingLowModeProjection c L (j+1)
  have hQ (w : Field D L) : Q w = Q (Q w) := (receivingMask_idempotent c L j w).symm
  have hPrev (b : Bool) : scalarPart (read D g L b j x y z) =
      scalarPart (read D g L b j (Q x) (Q y) (Q z)) :=
    read_scalar_eq_of_receivingMask D g L b j x y z (Q x) (Q y) (Q z) (hQ _) (hQ _) (hQ _)
  have hAdvance := (advance_eq_of_receivingMask D g L j x y z (Q x) (Q y) (Q z)
    (hQ _) (hQ _) (hQ _)).2
  have hTransfer (w : Field D L) : Q' (nativeReceivingTransfer D g L j w) =
      Q' (nativeReceivingTransfer D g L j (Q w)) := by
    have h := (advance_eq_of_receivingMask D g L j 0 0 w 0 0 (Q w) rfl rfl (hQ _)).2
    simpa only [advance_eq_transfer] using h
  have hNext := read_scalar_eq_of_receivingMask D g L true (j+1) _ _ _ _ _ _
    (hTransfer x) (hTransfer y) hAdvance
  exact (hPrev true).trans (hStep.trans (congrArg₂ (· + ·) (hPrev false).symm hNext.symm))

/-- The dressed one-shell decomposition applies to masked rooted
representatives under the ordinary one-step vacuum and parity guards. -/
theorem rootedWardRepresented_decompose
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (j : ℕ)
    (x y z : Field D L) (a b e : ℝ≥0∞)
    (hx : RootedWardRepresented D L hT κ ρ j x a)
    (hy : RootedWardRepresented D L hT κ ρ j y b)
    (hz : RootedWardRepresented D L hT κ ρ j z e) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let r := P.scalarRatio (limitLocalValues c (V j))
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (r * Complex.I * P.sqrtDisc, -r * ((w : ℤ) : ℂ) * P.sqrtDisc))
    ‖r‖ < 1 → scalarPart (V j L) = 0 →
    (∀ u : Finset (Fin (4 * irDim c L)), ¬ Even u.card → (basis _).repr (V j L - K) u = 0) →
    nativeReceivingVacuum D g L j ≠ 0 →
    (∀ k ∈ ({j,j+1} : Finset ℕ), scalarPart (packet7C3IntegrateMarks
      (packet7C3RetainedCovariance D L k) (V k L) (0,0,0)).ordinary ≠ 0) →
    scalarPart (read D g L true j x y z) = scalarPart (read D g L false j x y z) +
      scalarPart (read D g L true (j+1) (nativeReceivingTransfer D g L j x)
        (nativeReceivingTransfer D g L j y) (advance D g L j x y z)) := by
  intro P c V r K hr hV hEven hVac hRet
  apply ward_read_step_of_masked_decomposition D g L j x y z
  let Q := nativeReceivingLowModeProjection c L j
  have hCore := read_step_of_guards D g L hL j (Q x,Q y,Q z)
  dsimp only at hCore
  apply hCore
  · exact hr
  · exact hV
  · intro u hu
    exact ⟨hEven u hu, rootedWardRepresented_repr_odd_zero D L hT κ ρ j x a hx u hu,
      rootedWardRepresented_repr_odd_zero D L hT κ ρ j y b hy u hu,
      rootedWardRepresented_repr_odd_zero D L hT κ ρ j z e hz u hu⟩
  · exact hVac
  · exact hRet j (by simp)
  · have h := hRet (j+1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self (j+1)))
    simpa only [packet7C3IntegrateMarks] using h

end TiltedIsing.Impl.RG.Weak51.WardMerger
