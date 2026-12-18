-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedOrdinaryTrim
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedConnectedCutBudget
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredContactBudget
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.PositionTorusCarryBudget
import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim

/-! # Signed ordinary successor rows including restored contacts -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem ordinaryTrimBranch_coord_summable
    {I : Type*} {f : I → ℕ} {d : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) 0 (d i))
    (hf : ∀ i, 0 < f i) (he : ∀ i, Even (f i))
    (hd : ∀ i l, (d i l).length ≤ 2)
    (w : Window) (κ ρ R : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R)
    (ζ : ℂ) (hDiv : ‖ζ⁻¹‖ ≤ 2)
    (β : ∀ i, Fin (f i) → Bool × Bool) (ν : ∀ i, VM (f i) 0)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let T := packet7InitialRadius w.D/2*w.L
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let F := nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ ν
    nativeJetFamilyMass f T κ ρ R R d ν < ⊤ →
    Summable (fun p : NativePositionTrimFamilyLabel trim =>
      (basis _).coord u (finiteWindowTransferWord w (β p.1) ((trim p.1).directions p.2)
        Fin.elim0 (F p))) := by
  intro T hT _ _ F hRaw
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let B := NativePositionTrimFamilyLabel trim
  have hFin (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ
      hR (hf p) (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hRaw)
  have hPostLe : nativeJetFamilyMass (fun p : B => f p.1) T κ ρ (R/2) (R/2)
      (fun p => (trim p.1).directions p.2) F ≤
        32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * nativeJetFamilyMass f T κ ρ R R d ν := by
    simpa only [F, one_pow, one_smul] using nativePositionTorusCarry_trimmedMass_le
      trim hf he T κ ρ R hκ hρ.le hR 1 ζ (by rwa [mul_one]) ν hFin
  have hPost := hPostLe.trans_lt (ENNReal.mul_lt_top (by finiteness) hRaw)
  let (p : B) : IsFiniteMeasure (F p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ.le hρ
      (half_pos hR) (hf p.1) _ _ ((ENNReal.le_tsum p).trans_lt hPost)
  have hDirs (p : B) := receiverCap (trim p.1) (hd p.1) p.2
  obtain ⟨E,hE,hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass w
    (fun p : B => f p.1) κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR) u hu
    (fun p => β p.1) (fun p => (trim p.1).directions p.2) hDirs F hPost
  exact (tsum_enorm_ne_top_iff_summable_norm.mp
    ((ENNReal.tsum_le_tsum (hBound Fin.elim0)).trans_lt hE).ne).of_norm

private theorem ordinaryTrim_join_hasSum {I L : Type*} [Fintype L]
    {F : I → Type*} [∀ i, Fintype (F i)]
    (branch : (Σ i, F i) → ℂ) (atom : L → ℂ) (y : ℂ)
    (hBranch : Summable branch)
    (hRead : (∑' i, ∑ b : F i, branch ⟨i,b⟩) + ∑ l, atom l = y) :
    HasSum (Sum.elim branch atom) y := by
  have hValue : (∑' i, branch i) + ∑ l, atom l = y := by
    rw [hBranch.tsum_sigma' fun i => hBranch.sigma_factor i]
    simpa only [tsum_fintype] using hRead
  rw [← hValue]
  exact HasSum.sum (f := Sum.elim branch atom) hBranch.hasSum (hasSum_fintype atom)

/-- The ordered Taylor branches and restored atoms are one absolutely
summable family on a conserving coordinate of the outgoing mask. -/
theorem finiteWindowGroupedOrdinaryTrim_hasSum_of_incoming
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (U : SelectedPlaneWords) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let V := packet9PilotAmplitudeHistory w g J 0
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let X := gmt20NativeShellInput P c w.L z (logNormalized (V j))
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let ν (p : I) := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.2.1 p.2.2
    let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (d p)
      (K p).degree_even (K p).degree_pos (Nat.zero_le 2)
    let G := nativePositionTrimGeometryT T R hR
    let A (l : NativePositionLocalLabel 0) := (∑' p, nativePositionContactAmplitude
      (trim p) G (K p).colors (1+z') (ν p) l) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let B := NativePositionTrimFamilyLabel trim
    let branch (p : B) := finiteWindowTransferWord w (K p.1).colors ((trim p.1).directions p.2)
      Fin.elim0 (nativePositionTrimFamily trim G (1+z') ν p)
    let atom (l : NativePositionLocalLabel 0) := finiteWindowTransferWord w (labels.colors 0 l)
      (labels.directions 0 l) Fin.elim0 (VectorMeasure.dirac 0 (A l))
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    (∀ Y, b.coord u (Q' Y) = b.coord u Y) → scalarPart (V j) ≠ 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    (∀ f β, Even f → 0 < f → IsFiniteMeasure (U f 0 β Fin.elim0).variation) →
    (∀ v, HasSum (fun p : SelectedScalarInputWord => b.coord v (Q (finiteWindowTransferWord w
      (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 (U p.1.val 0 p.2 Fin.elim0))))
      (b.coord v (Q X))) →
    (∑' r, finiteWindowGroupedCutMass (r := r) w g j κ ρ R R U Fin.elim0 Fin.elim0) < ⊤ →
    ‖(1+z')⁻¹‖ ≤ 2 →
    HasSum (Sum.elim (fun p : B => b.coord u (branch p))
      (fun l : NativePositionLocalLabel 0 => b.coord u (atom l)))
      (b.coord u (Q' (gmt20NativeShellInput P c w.L z' (logNormalized (V (j+1)))))) := by
  classical
  intro c T P R hR hT _ _ V z z' C X Q Q' b I K d ν trim G A labels B branch atom
    hNeutral hMask hVac hLog hUV hRows hCut hDiv
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hRaw : nativeJetFamilyMass (fun p : I => (K p).degree) T κ ρ R R d ν < ⊤ := by
    unfold nativeJetFamilyMass
    rwa [ENNReal.tsum_sigma']
  have hMask₀ (Y : Alg (irDim c w.L)) : b.coord u (Q Y) = b.coord u Y := by
    rw [← hMask (Q Y)]
    have hc : 0 < c := by
      have h := packet7InitialRadius_half_pos w.D
      change 0 < c/2 at h
      linarith
    change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
      (nativeReceivingLowModeProjection c w.L j Y)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
  have hDirs (p : I) (l : Fin (K p).degree) : (d p l).length ≤ 2 :=
    selectedPlaneDirections_length_le_two
      ((p.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  have hAbs : Summable (fun p : B => b.coord u (branch p)) :=
    ordinaryTrimBranch_coord_summable trim (fun p => (K p).degree_pos)
      (fun p => (K p).degree_even) hDirs w κ ρ R hκ hρ hR (1+z') hDiv
      (fun p => (K p).colors) ν u hu hRaw
  have h := finiteWindowGroupedOrdinaryTrim_coord_eq_of_incoming w g j κ ρ hκ hρ U J u hu
    hNeutral hMask hVac hLog hUV hRows hRaw
  have hAtom (l : NativePositionLocalLabel 0) :
      b.coord u (atom l) =
        (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c w.L T
          (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹ (b.coord u) (labels.colors 0 l)
          (fun k => (labels.directions 0 l k).map ![(1,0),(0,1)]) 0 * A l := by
    refine (finiteWindowTransferWord_coord_dirac_zero w
      (labels.colors 0 l) (labels.directions 0 l) Fin.elim0 (A l) u ?_).trans ?_
    · exact fun x => (hNeutral x).trans (Fin.prod_univ_zero _).symm
    · exact (mul_assoc _ _ _).symm
  have hBranch (p : I) (t : (trim p).Branch) :
      b.coord u (branch ⟨p,t⟩) =
        b.coord u (Q (finiteWindowTransferWord w (K p).colors ((trim p).directions t) Fin.elim0
          ((1+z')⁻¹ ^ ((K p).degree/2) • (trim p).measure G (ν p) t))) := by
    rw [hMask₀]
    rfl
  have hRead : (∑' p, ∑ t : (trim p).Branch, b.coord u (branch ⟨p,t⟩)) +
      (∑ l, b.coord u (atom l)) =
        b.coord u (Q' (gmt20NativeShellInput P c w.L z' (logNormalized (V (j+1))))) := by
    simp_rw [hBranch,hAtom]
    exact h.2
  exact ordinaryTrim_join_hasSum (fun p : B => b.coord u (branch p))
    (fun l => b.coord u (atom l)) _ hAbs hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
