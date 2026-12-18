-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.GMT20UVVacuumGuard

/-! # Opposite transfers in the signed finite-window exterior sum -/

public section

open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem scalar_translate (c L T : ℝ) (x : ℝ × ℝ) (V : Alg (irDim c L)) :
    scalarPart (nativeOrdinaryTranslate c L T x V) = scalarPart V := by
  unfold nativeOrdinaryTranslate
  rw [show scalarPart = (basis _).coord ∅ from rfl]
  simp only [Module.Basis.coord_apply, repr_torus, Finset.prod_empty, one_mul]

private theorem scalar_preparation_eq_of_vacuum_eq (P : GMT20Parameters) (c L : ℝ)
    (z : ℂ) (U V : Alg (irDim c L)) (h : scalarPart U = scalarPart V) :
    scalarPart (gmt20NativeShellInput P c L z (logNormalized U)) =
      scalarPart (gmt20NativeShellInput P c L z (logNormalized V)) := by
  simp only [gmt20NativeShellInput, scalarPart_rescaleEven, map_sub, scalarPart_localQuadratic,
    sub_zero, scalarPart_logNormalized_eq, h]

private theorem scalar_character_separates (T : ℝ) (hT : 0 < T) (q p : ℤ × ℤ)
    (h : ∀ x, finiteWindowTransferCharacter T x q * finiteWindowTransferCharacter T x p = 1) :
    q + p = 0 := by
  have hg (x : ℝ × ℝ) :
      Complex.exp (Complex.I *
        (dot (packet7C3WardPeriodicMode T q) x + dot (packet7C3WardPeriodicMode T p) x : ℝ)) = 1 := by
    have hx := congrArg Inv.inv (h x)
    rw [mul_inv_rev, inv_one, finiteWindowTransferCharacter_inv_eq_fourier,
      finiteWindowTransferCharacter_inv_eq_fourier, mul_comm, ← Complex.exp_add,
      ← mul_add, ← Complex.ofReal_add] at hx
    exact hx
  apply Prod.ext
  · change q.1 + p.1 = 0
    by_contra hne
    let s : ℤ := q.1 + p.1
    have hs : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hArg : dot (packet7C3WardPeriodicMode T q) (T / (2*s),0) +
        dot (packet7C3WardPeriodicMode T p) (T / (2*s),0) = Real.pi := by
      simp only [packet7C3WardPeriodicMode, dot, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, mul_zero, add_zero]
      field_simp [hT.ne', hs]
      push_cast [s]
      ring
    have hx := hg (T / (2*s),0)
    rw [hArg, mul_comm, Complex.exp_pi_mul_I] at hx
    norm_num at hx
  · change q.2 + p.2 = 0
    by_contra hne
    let s : ℤ := q.2 + p.2
    have hs : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hArg : dot (packet7C3WardPeriodicMode T q) (0,T / (2*s)) +
        dot (packet7C3WardPeriodicMode T p) (0,T / (2*s)) = Real.pi := by
      simp only [packet7C3WardPeriodicMode, dot, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, mul_zero, zero_add]
      field_simp [hT.ne', hs]
      push_cast [s]
      ring
    have hx := hg (0,T / (2*s))
    rw [hArg, mul_comm, Complex.exp_pi_mul_I] at hx
    norm_num at hx

/-- At a regular shell, a finite signed entry contributes only when its
two density transfers sum to zero. The conclusion is for the complete
exterior readout, including the one-block subtraction. -/
theorem finiteWindow_exteriorEntry_eq_zero_of_transfer_neutrality_failure
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j < jointStop w)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (h : (r 0).2.1.val - (r 0).1.val + ((r 1).2.1.val - (r 1).1.val) ≠ 0) :
    (∑ e, finiteExteriorTerm w g J r j e) = 0 := by
  classical
  let F := entryShell w g J r j
  let Q (i : Fin 2) := (r i).2.1.val - (r i).1.val
  have hFin : (∑ e, finiteExteriorTerm w g J r j e) = gmt20MixedDerivative F := by
    simpa only [F, tsum_fintype, finitePairValue] using
      (finiteExterior_hasSum_of_jets w g J r j hj.le hreg
        (packet9HistoryMarks_of_regular w g J r j hj.le)).tsum_eq
  rw [hFin]
  by_contra hn
  apply h (scalar_character_separates w.L w.pos (Q 0) (Q 1) ?_)
  intro x
  let a (i : Fin 2) := finiteWindowTransferCharacter w.L x (Q i)
  have hPhase (t : Fin 2 → ℂ) : F t = F (fun i => t i * a i) := by
    simp only [F, ← packet9PilotAmplitudeShell_onehot_eq_entryShell,
      packet9PilotAmplitudeShell, hj, ite_true]
    have hv (k : ℕ) := congrArg scalarPart
      (finiteWindow_amplitudeHistory_translate w g J
        (fun i e => if e = r i then t i else 0) k w.L x hModes)
    simp only [scalar_translate] at hv
    have ha : (fun i e => finiteWindowTransferCharacter w.L x (e.2.1.val - e.1.val) *
      (if e = r i then t i else 0)) = fun i e => if e = r i then t i * a i else 0 := by
      funext i e
      by_cases he : e = r i
      · subst e
        simp only [ite_true, a, Q, mul_comm]
      · simp only [he, ite_false, mul_zero]
    simp only [ha] at hv
    rw [hv (j+1)]
    rw [scalar_preparation_eq_of_vacuum_eq _ _ _ _ _ _ (hv j)]
  have he := congrArg gmt20MixedDerivative (funext hPhase)
  rw [mixedDerivative_scaleSlots _ _ ((packet9EntryShellReadout_of_scalarRegularity
    w g J j hreg).2.1 r), Fin.prod_univ_two] at he
  exact (mul_right_cancel₀ hn (by rw [one_mul, ← he] : a 0 * a 1 *
    gmt20MixedDerivative F = 1 * gmt20MixedDerivative F))

/-- On the signed scalar exit, the second-slot filter can be imposed
together with the opposite first-slot filter. Both sides include the
zero transfer and use the same calibrated mode amplitudes. -/
theorem finiteWindow_exteriorOppositeTransfers_eq_secondFibre
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w) (q : ℤ × ℤ)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let tr (e : PilotEntry w) : ℤ × ℤ := e.2.1.val - e.1.val
    let a (i : Fin 2) (e : PilotEntry w) : ℂ :=
      if tr e = (if i = 0 then q else -q) then 1 else 0
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => tr (r 1) = -q),
        ∑ e, finiteExteriorTerm w g J r j e := by
  classical
  intro tr a
  have hSum := gmt20MixedDerivative_modeAmplitude_sum (packet9PilotAmplitudeShell w g J j) a
    (packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j)
  rw [hSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hRow : (fun t : Fin 2 → ℂ =>
      packet9PilotAmplitudeShell w g J j (fun i e => if e = r i then t i * a i e else 0)) =
      fun t => entryShell w g J r j (fun i => t i * a i (r i)) := by
    funext t
    rw [← packet9PilotAmplitudeShell_onehot_eq_entryShell w g J r _ j]
    congr 1
    funext i e
    by_cases he : e = r i <;> simp [he]
  rw [hRow, mixedDerivative_scaleSlots _ _ ((packet9EntryShellReadout_of_scalarRegularity
    w g J j hreg).2.1 r), Fin.prod_univ_two]
  have hExterior : (∑ e, finiteExteriorTerm w g J r j e) =
      gmt20MixedDerivative (entryShell w g J r j) := by
    simpa only [tsum_fintype, finitePairValue] using
      (finiteExterior_hasSum_of_jets w g J r j hj.le hreg
        (packet9HistoryMarks_of_regular w g J r j hj.le)).tsum_eq
  rw [← hExterior]
  by_cases h₁ : tr (r 1) = -q
  · by_cases h₀ : tr (r 0) = q
    · simp [a, h₀, h₁]
    · have hne : tr (r 0) + tr (r 1) ≠ 0 := by
        rw [h₁, ← sub_eq_add_neg]
        exact sub_ne_zero.mpr h₀
      rw [finiteWindow_exteriorEntry_eq_zero_of_transfer_neutrality_failure
        w g J r j hj hModes hreg hne]
      simp
  · simp [a, h₁]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
