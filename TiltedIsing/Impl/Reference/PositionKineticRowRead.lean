-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactSlopeReadout
public import TiltedIsing.Impl.Reference.PositionTorusTrimReadout
public import TiltedIsing.Impl.Reference.SquareChartKineticHigherJet
public import TiltedIsing.Impl.Reference.SquareChartKineticWord
public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
public import TiltedIsing.Impl.Reference.PositionKineticAtoms
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticLimit
public import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Kinetic read of one torus row at outgoing divisor one

The second kinetic test of an untrimmed ordinary torus row is the kinetic
test of its Taylor branches plus its contact atoms at outgoing divisor one.
Only the kinetic label of positive chirality with an axis-one derivative on
the second field contributes to the atoms; its factor is `sqrtDisc * I`. -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A linear identity that holds on every translation-neutral pair
coordinate retained by the receiving mask holds for the second kinetic
test, when the four kinetic modes are retained by the mask. -/
theorem nativeKineticTestTwo_of_maskedPairCoords (c L T : ℝ) (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j)
    {ι : Type*} (s : Finset ι) (X : ι → Alg (irDim c L)) (Y : Alg (irDim c L)) (k : ℂ)
    (h : ∀ u : Finset (Fin (4*irDim c L)), u.card = 2 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z) →
      ∑ i ∈ s, (basis _).coord u (X i) = k * (basis _).coord u Y) :
    ∑ i ∈ s, nativeKineticTestTwo c L (X i) = k * nativeKineticTestTwo c L Y := by
  classical
  have hProbe (n : ℤ × ℤ) (hn4 : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ∑ i ∈ s, nativeSourceProbe c L n 1 1 (X i) = k * nativeSourceProbe c L n 1 1 Y := by
    obtain ⟨hn, hp⟩ := hMode n hn4
    let p := irEquiv c L (⟨n,hn⟩,(1 : ℤˣ))
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    have hne : phiIdx p true ≠ phiIdx p false := by
      intro h
      have := congrArg Fin.val h
      simp [phiIdx] at this
    have hcard : u.card = 2 := Finset.card_pair hne
    have hu : ∀ i ∈ u, blockMode i ∈ lowShellModes c L j := by
      simp only [u, Finset.mem_insert, Finset.mem_singleton]
      rintro i (rfl | rfl) <;> simpa only [blockMode_phi] using hp
    have hMask (Z : Alg (irDim c L)) :
        (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z := by
      rw [nativeReceivingLowModeProjection_eq]
      simp only [Module.Basis.coord_apply, repr_torus]
      rw [Finset.prod_eq_one (fun i hi => ite_eq_left (hu i hi)), one_mul]
    have hP : nativeSourceProbe c L n 1 1 =
        ((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1)) • (basis _).coord u := by
      simp only [nativeSourceProbe, dite_eq_left hn]
      rfl
    have H := h u hcard (nativeCenteredRetainedTranslation_phiPair_neutral c L T p) hMask
    simp only [hP, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, H]
    ring
  simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hProbe (0,0) (by simp), hProbe (0,-1) (by simp), hProbe (-1,0) (by simp),
    hProbe (-1,-1) (by simp)]
  ring

/-- Restored words off exterior degree two have zero second kinetic test. -/
theorem nativeKineticTestTwo_pairedJetWord_eq_zero_of_degree_ne {f m : ℕ} (c L T : ℝ)
    [Fact (0 < T)] (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j)
    (hf : f ≠ 2) (a : ℂ) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a β dirs V) = 0 := by
  have H := nativeKineticTestTwo_of_maskedPairCoords c L T j hMode (Finset.univ : Finset Unit)
    (fun _ => nativeSuccessorPairedJetWord c L T a β dirs V) 0 0 (fun u hu _ _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton, zero_mul]
      exact nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs V
        (by rw [hu]; exact fun h => hf h.symm))
  simpa using H

/-- **Kinetic read of one torus row.** The second kinetic test of a raw
ordinary row is the kinetic test of its torus Taylor branches plus the
kinetic test of its ordered local contact atoms at outgoing divisor one. -/
theorem NativePositionTrim.kinetic_T {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (c L T r κ : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j)
    (a : ℂ) (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤)
    (hRows : ∀ b, IsFiniteMeasure
      (trim.measure (nativePositionTrimGeometryT T r hr) U b).variation) :
    let Q := nativeReceivingLowModeProjection c L j
    let K := nativeKineticTestTwo c L
    K (Q (nativeSuccessorPairedJetWord c L T a β dirs U)) =
      (∑ b, K (Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (trim.measure (nativePositionTrimGeometryT T r hr) U b)))) +
      nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β 1 K U := by
  classical
  intro Q K
  let σ := nativePositionTrimGeometryT T r hr
  let X : trim.Branch ⊕ NativePositionLocalLabel 0 → Alg (irDim c L) :=
    Sum.elim (fun b => Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (trim.measure σ U b)))
      (fun l => nativeSuccessorPairedJetWord c L T a
        (nativePositionLocalWordLabels.colors 0 l) (nativePositionLocalWordLabels.directions 0 l)
        (VectorMeasure.dirac
          (0 : (Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ)
          (nativePositionContactAmplitude trim σ β 1 U l)))
  have H := nativeKineticTestTwo_of_maskedPairCoords c L T j hMode Finset.univ X
    (Q (nativeSuccessorPairedJetWord c L T a β dirs U)) 1 (fun u _ hN hMask => by
      rw [Fintype.sum_sum_type]
      simp only [X, Sum.elim_inl, Sum.elim_inr, one_mul]
      have H1 := trim.maskedCoord_T c L T r κ hr hκ j a β u hN U hU hRows hMask
      have H2 := nativePositionContactAtomRead_eq_contactReadT (m := 0) trim c L T r hr a u hN
        β 1 U
      unfold nativePositionContactAtomRead at H2
      simp only [inv_one, one_pow, one_mul] at H2
      rw [H1, H2]
      ring)
  rw [Fintype.sum_sum_type] at H
  simp only [X, Sum.elim_inl, Sum.elim_inr, one_mul] at H
  unfold nativePositionContactAtomRead
  exact H.symm

/-- A quadratic local contact whose ordered label fails the canonical
guard has amplitude zero. -/
theorem nativePositionContactAmplitude_inl_eq_zero_of_guard {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ)
    (γ : Fin 2 → Bool × Bool) (s : Option (Fin 2 × Fin 2))
    (hg : nativePositionLocalColorIndex (γ 1) < nativePositionLocalColorIndex (γ 0) ∨
      nativePositionQuadraticContactDirs s 0 ≠ [] ∨
      (γ 0 = γ 1 ∧ nativePositionQuadraticContactDirs s 1 = [])) :
    nativePositionContactAmplitude trim geometry β ζ U
      (Sum.inl (γ, s) : NativePositionLocalLabel 0) = 0 := by
  classical
  unfold nativePositionContactAmplitude
  dsimp only
  split_ifs with h h₂ h₄
  · have h2 : f = 2 := h
    subst h2
    rw [List.sum_eq_zero, mul_zero]
    intro x hx
    obtain ⟨⟨d, b⟩, -, rfl⟩ := List.mem_map.mp hx
    rw [nativePositionQuadraticContactSign]
    split_ifs with hc
    · rw [zero_mul]
    all_goals exact absurd hg hc
  · exact (h₂ h).elim
  · exact (h₂ h).elim
  · rfl

/-- The second kinetic test of a quadratic local atom at the origin is the
pinned kinetic read times the amplitude. -/
theorem nativeKineticTestTwo_pairAtom (c L T : ℝ) [Fact (0 < T)] (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j)
    (a : ℂ) (γ : Fin 2 → Bool × Bool) (d : Fin 2 → List (Fin 2)) (α : ℂ) :
    nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a γ d
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) α)) =
      (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a (nativeKineticTestTwo c L) γ
        (fun i => (d i).map ![(1,0),(0,1)]) 0 * α := by
  rw [← nativeKineticTestTwo_lowModeProjection c L j hMode,
    nativeSquareKineticPairedJetWord_eq_pinned c L T j a hMode]
  simp only [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']
  rw [mul_assoc]
  rfl

/-- A bare quadratic atom at the origin has zero pinned kinetic read. -/
theorem nativeKineticTestTwo_pairAtom_bare
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (γ : Fin 2 → Bool × Bool) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := ((Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc))⁻¹ : ℝ)
    (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a (nativeKineticTestTwo c L) γ
      (fun i => (nativePositionQuadraticContactDirs none i).map ![(1,0),(0,1)]) 0 = 0 := by
  intro c T a
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  have H := nativeKineticTestTwo_retainedPair_area D hL hMode γ 0
  simp only at H
  have hPhase : nativeKineticPhaseTwo T ((0 : Fin 2 → ℝ × ℝ) 1 - (0 : Fin 2 → ℝ × ℝ) 0) = 0 := by
    have := norm_nativeKineticPhaseTwo_le hT ((0 : Fin 2 → ℝ × ℝ) 1 - (0 : Fin 2 → ℝ × ℝ) 0)
    simpa using this
  rw [hPhase, mul_zero, ite_self] at H
  unfold nativeOrdinaryLabelledRetainedRead
  simp only [nativePositionQuadraticContactDirs, List.map_nil, nativeOrdinaryOccurrenceJet_nil]
  exact H

/-- A quadratic atom at the origin with one derivative has the pinned
kinetic read `sqrtDisc * I` times the second coordinate of the signed
derivative direction, on the positive-chirality colours. -/
theorem nativeKineticTestTwo_pairAtom_slope
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (γ : Fin 2 → Bool × Bool) (k x : Fin 2) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let w := if k = 0 then -E x else E x
    (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a (nativeKineticTestTwo c L) γ
      (fun i => (nativePositionQuadraticContactDirs (some (k, x)) i).map E) 0 =
      if (γ 0 = (true,true) ∧ γ 1 = (true,false)) ∨ (γ 0 = (true,false) ∧ γ 1 = (true,true))
      then (Q.sqrtDisc : ℂ) * (Complex.I * (w.2 : ℂ)) else 0 := by
  intro c T Q a E w
  have H := nativeKineticTestTwo_retainedPair_oneJet_area D hL hMode γ k (E x) 0
  simp only [Pi.zero_apply, sub_self, norm_zero, mul_zero, zero_mul] at H
  have hd : (fun i => (nativePositionQuadraticContactDirs (some (k, x)) i).map E) =
      fun i => if i = k then [E x] else [] := by
    funext i
    simp only [nativePositionQuadraticContactDirs]
    split_ifs <;> rfl
  unfold nativeOrdinaryLabelledRetainedRead
  rw [hd]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp H)

/-- **Kinetic read of the contact atoms.** Under the second kinetic test the
ordered local contact atoms of one ordinary row read out to `sqrtDisc * I`
times the amplitude of the kinetic label of positive chirality with an
axis-one derivative on the second field. -/
theorem nativePositionContactAtomRead_kinetic
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n,hn⟩,(1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    nativePositionContactAtomRead trim c L T a geometry β ζ (nativeKineticTestTwo c L) V =
      (Q.sqrtDisc : ℂ) * (Complex.I *
        nativePositionContactAmplitude trim geometry β ζ V (nativePositionKineticLabel true 1)) := by
  classical
  intro c T Q a
  have hMode' : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L :=
    fun n hn => (hMode n hn).1
  let amp := nativePositionContactAmplitude trim geometry β ζ V
  unfold nativePositionContactAtomRead
  rw [Finset.sum_eq_single (nativePositionKineticLabel true 1) ?_ (by simp)]
  · refine (nativeKineticTestTwo_pairAtom c L T j hMode a (nativePositionLocalPairColors true)
      (nativePositionQuadraticContactDirs (some (1, 1))) (amp _)).trans ?_
    rw [nativeKineticTestTwo_pairAtom_slope D hL hMode' (nativePositionLocalPairColors true) 1 1]
    simp [nativePositionLocalPairColors, amp]
    ring
  · intro l _ hl
    rcases l with ⟨γ, _ | ⟨k, x⟩⟩ | γ
    · refine (nativeKineticTestTwo_pairAtom c L T j hMode a γ
        (nativePositionQuadraticContactDirs none) (amp _)).trans ?_
      rw [nativeKineticTestTwo_pairAtom_bare D hL hMode' γ, zero_mul]
    · refine (nativeKineticTestTwo_pairAtom c L T j hMode a γ
        (nativePositionQuadraticContactDirs (some (k, x))) (amp _)).trans ?_
      rw [nativeKineticTestTwo_pairAtom_slope D hL hMode' γ k x]
      by_cases hgood : (γ 0 = (true,true) ∧ γ 1 = (true,false)) ∨
          (γ 0 = (true,false) ∧ γ 1 = (true,true))
      · simp only [hgood, ↓reduceIte]
        by_cases hx : x = 0
        · subst hx
          split_ifs <;> simp
        · have hx1 : x = 1 := by omega
          subst hx1
          have hz : amp (Sum.inl (γ, some (k, 1)) : NativePositionLocalLabel 0) = 0 := by
            apply nativePositionContactAmplitude_inl_eq_zero_of_guard
            rcases hgood with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · have hk : k = 0 := by
                by_contra hk
                have hk1 : k = 1 := by omega
                apply hl
                subst hk1
                have hγ : γ = nativePositionLocalPairColors true := by
                  funext i
                  fin_cases i <;> simp [nativePositionLocalPairColors, h0, h1]
                rw [hγ]
                rfl
              subst hk
              right; left
              simp [nativePositionQuadraticContactDirs]
            · left
              simp [h0, h1, nativePositionLocalColorIndex]
          rw [hz, mul_zero]
      · simp only [hgood, ↓reduceIte, zero_mul]
    · exact nativeKineticTestTwo_pairedJetWord_eq_zero_of_degree_ne c L T j hMode
        (by show (4 : ℕ) ≠ 2; decide) _ _ _ _

/-- Every torus Taylor branch of an ordinary quadratic row carries at least
two derivatives. -/
theorem NativePositionTrim.two_le_order_directions {dirs : Fin 2 → List (Fin 2)}
    (trim : NativePositionTrim 2 (0 : Fin 2).val dirs) (b : trim.Branch) :
    2 ≤ ordinaryJetOrder (trim.directions b) := by
  cases trim with
  | keep h =>
    change 2 ≤ ordinaryJetOrder dirs
    have : 3 ≤ 2/2 + (ordinaryJetOrder dirs + 0) := h
    omega
  | quadratic hf hm h =>
    change 2 ≤ ordinaryJetOrder (nativeSquareQuadraticDirs b)
    simp [ordinaryJetOrder, nativeSquareQuadraticDirs]
  | slope hf hm h =>
    change 2 ≤ ordinaryJetOrder (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b)
    simp only [ordinaryJetOrder, Fin.sum_univ_two] at h ⊢
    simp only [nativeSquareQuadraticSlopeDirs, Matrix.cons_val_zero, Matrix.cons_val_one]
    show 2 ≤ (dirs 0).length + ((dirs 1).length + 1)
    omega
  | quartic hf => exact absurd hf (by decide)
  | marked _ hm => exact absurd hm (by decide)

/-- For a quadratic row with at least one derivative, the labelled mass is
monotone in the scale. -/
theorem nativeJetMass_two_mono_scale {dirs : Fin 2 → List (Fin 2)} (hOrder : 1 ≤ ordinaryJetOrder dirs)
    (T κ ρ s s' r : ℝ) [Fact (0 < r*T)] (hs : 0 < s) (hss : s ≤ s')
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ s r dirs U ≤ nativeJetMass T κ ρ s' r dirs U := by
  unfold nativeJetMass
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hs' : 0 < s' := hs.trans_le hss
  obtain ⟨k, hk⟩ : ∃ k, ordinaryJetOrder dirs + 0 = k + 1 := ⟨ordinaryJetOrder dirs - 1, by omega⟩
  rw [hk, Real.sq_sqrt hs.le, Real.sq_sqrt hs'.le]
  have e (t : ℝ) (ht : 0 < t) : ρ^2 * t * t^(k+1) / t^2 = ρ^2 * t^k := by
    field_simp
    ring
  rw [e s hs, e s' hs']
  gcongr

/-- **Kinetic error of the Taylor branches.** The second kinetic tests of
the torus Taylor branches of one ordinary row are bounded by the
inverse period times their mass. Off exterior degree two they vanish. -/
theorem NativePositionTrim.kinetic_branches_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)] [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, (1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ)
    [∀ b, IsFiniteMeasure (trim.measure geometry U b).variation] (s : ℝ) (hs : r/2 ≤ s) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖∑ b, nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a β (trim.directions b) (trim.measure geometry U b)))‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T * r * ρ^2))) *
        ∑ b, nativeJetMass T κ ρ s r (trim.directions b) (trim.measure geometry U b) := by
  classical
  intro c T Q a
  by_cases hf : f = 2
  · subst hf
    refine (enorm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have H := nativeSquareKineticPairedHigherJet_le_pretrim D hL j κ ρ r hr hκ hρ hFine hMode β
      (trim.directions b) (trim.two_le_order_directions b) (trim.measure geometry U b)
    refine H.trans (mul_le_mul' le_rfl ?_)
    rw [← nativeJetMass_zeroSources]
    have h2 := trim.two_le_order_directions b
    exact nativeJetMass_two_mono_scale (by omega) T κ ρ (r/2) s r (half_pos hr) hs _
  · have hZero (b : trim.Branch) : nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a β (trim.directions b) (trim.measure geometry U b))) =
          0 := by
      rw [nativeKineticTestTwo_lowModeProjection c L j hMode]
      exact nativeKineticTestTwo_pairedJetWord_eq_zero_of_degree_ne c L T j hMode hf a β _ _
    simp [hZero]

section UndividedRows

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k})

/-- The masked kinetic tests of the torus Taylor branches of one untrimmed
undivided tuple row. -/
@[expose] noncomputable def nativePositionUndividedRowBranchKinetic : ℂ :=
  let c := packet7InitialRadius D
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k
  let trim := K.trim (fun l => labels.directions _ (p l)) (nativePositionSourceDegree_le 0)
  let σ := nativePositionTrimGeometryT (c/2*L) ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _))
  ∑ b, nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j
    (nativeSuccessorPairedJetWord c L (c/2*L) a K.colors (trim.directions b)
      (trim.measure σ (nativePositionUndividedTupleRow labels D g j L U p k) b)))

/-- The raw kinetic contact amplitude at outgoing divisor one of one
untrimmed undivided tuple row: kinetic label of positive chirality with an
axis-one derivative on the second field. -/
@[expose] noncomputable def nativePositionUndividedRowKineticContact : ℂ :=
  let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k
  nativePositionContactAmplitude (K.trim (fun l => labels.directions _ (p l))
      (nativePositionSourceDegree_le 0))
    (nativePositionTrimGeometryT (packet7InitialRadius D/2*L) ((2 : ℝ)^j)⁻¹
      (inv_pos.mpr (pow_pos zero_lt_two _)))
    K.colors 1 (nativePositionUndividedTupleRow labels D g j L U p k)
    (nativePositionKineticLabel true 1)

end UndividedRows

/-- **Kinetic read of the untrimmed undivided tuple rows.** On the selected
torus, for an ordered ordinary tuple of finite incoming rows with finite
weighted masses, the second kinetic test of each untrimmed undivided row is
the kinetic test of its torus Taylor branches plus `sqrtDisc * I` times the
amplitude of its kinetic contact at outgoing divisor one. -/
theorem selectedPositionUndividedTupleRow_kinetic_eq
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      (2 * Real.pi / c) * 2^j ≤ L →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation],
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U n i).variation) < ⊤) →
      ∀ {r : ℕ} (p : NativePositionShellTuple I 0 r)
        (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
          0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}),
      let Q := packet7C3Parameters D
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k
      let dirsP := fun l => labels.directions _ (p l)
      let row := nativePositionUndividedTupleRow labels D g j L U p k
      nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L (T L) a K.colors
          (K.directions dirsP) row) =
        nativePositionUndividedRowBranchKinetic labels D g j L U p k +
        (Q.sqrtDisc : ℂ) * (Complex.I * nativePositionUndividedRowKineticContact labels D g j L U p k) := by
  obtain ⟨κ₀, hκ₀, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D R c T hz L hL _ _ _ κ hκ hκ₀' hSize I labels hDirs U _ hU r p k Q a K dirsP row
  let trim := K.trim dirsP (nativePositionSourceDegree_le 0)
  let σ := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j := by
    intro n hn
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      (packet7Radius_pos D) hL j hSize n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn', h 1⟩
  obtain ⟨hRowFin, hRowW⟩ := hFin i g j hz hL κ hκ.le hκ₀' K 0 dirsP (fun l a => hDirs _ _ a)
    (fun l => labels.even _ (p l)) (Fin.elim0 : Fin 0 → Σ l : Fin (r+1),
      Fin (nativePositionTupleSector 0 l).val) (fun _ => 1) 1 (fun l => U _ (p l))
    (fun l => hU _ (p l))
  have : IsFiniteMeasure row.variation := hRowFin
  have hRows (b : trim.Branch) : IsFiniteMeasure (trim.measure σ row b).variation :=
    NativePositionTrim.measure_isFiniteMeasure_T trim b K.degree_pos (T L) κ R hR hκ row hRowW
  have ha : (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹ =
      (((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
  have H := trim.kinetic_T c L (T L) R κ hR hκ j hMode a K.colors row hRowW hRows
  have HA := nativePositionContactAtomRead_kinetic D hL j hMode trim σ K.colors 1 row
  simp only at H HA
  rw [← ha] at HA
  rw [← nativeKineticTestTwo_lowModeProjection c L j hMode, H, HA]
  rfl

/-- **Kinetic error of one undivided row.** The kinetic tests of the torus
Taylor branches of one untrimmed undivided tuple row are bounded by the
inverse period times the mass of the branches at the half radius. -/
theorem nativePositionUndividedRowBranchKinetic_enorm_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ / 2 * (packet7InitialRadius D / 2 * L))]
    (hSize : (2 * Real.pi / packet7InitialRadius D) * 2^j ≤ L)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hFine : Real.pi / (packet7InitialRadius D / 2 * L) ≤ ((2 : ℝ)^j)⁻¹ / 2 / 2)
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    let trim := K.trim (fun l => labels.directions _ (p l)) (nativePositionSourceDegree_le 0)
    let σ := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let row := nativePositionUndividedTupleRow labels D g j L U p k
    (∀ b, IsFiniteMeasure (trim.measure σ row b).variation) →
    ‖nativePositionUndividedRowBranchKinetic labels D g j L U p k‖ₑ ≤
      ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc * (2 * Real.pi / (T * (R/2) * ρ^2))) *
        ∑ b, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b) (trim.measure σ row b) := by
  intro c T R K trim σ row hRows
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j := by
    intro n hn
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      (packet7Radius_pos D) hL j hSize n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn', h 1⟩
  have ha : (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹ =
      (((Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc))⁻¹ : ℝ) : ℂ) :=
    (Complex.ofReal_inv _).symm
  have H := NativePositionTrim.kinetic_branches_le D hL j κ ρ (R/2) (half_pos hR) hκ hρ hFine hMode
    trim σ K.colors row (R/2) (by linarith)
  simp only at H
  unfold nativePositionUndividedRowBranchKinetic
  simp only
  rw [ha]
  exact H

/-- **K1b: the undivided kinetic test as branches plus kinetic contacts.**
On the guarded native run with summable scalar logarithm at depth `j`, on a
dyadically large period, for a position family of finite incoming rows with
finite weighted masses whose ordinary words reconstruct the depth-`j` shell
input on the receiving mask, the order sums of `1/(r+1)` times, over the
untrimmed undivided rows of each ordinary tuple, the kinetic tests of their
torus Taylor branches plus `sqrtDisc * I` times their kinetic contact
amplitudes at outgoing divisor one, sum to the second kinetic test of the
native potential at depth `j+1`. No successor ratio or divisor enters. -/
theorem selectedPositionOrdinaryKineticTest_hasSum_branchesAndContacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      (2 * Real.pi / c) * 2^j ≤ L →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation],
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U n i).variation) < ⊤) →
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let A := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let Pr := nativeReceivingLowModeProjection c L j
      let bs := basis (irDim c L)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute A) n)‖) →
      (∀ v, Summable fun i => ‖bs.coord v (Pr (Y i))‖) →
      (∀ v, HasSum (fun i => bs.coord v (Pr (Y i))) (bs.coord v (Pr A))) →
      HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, ((r+1 : ℕ) : ℂ)⁻¹ *
          ∑ k, (nativePositionUndividedRowBranchKinetic labels D g j L U p k +
            (Q.sqrtDisc : ℂ) * (Complex.I *
              nativePositionUndividedRowKineticContact labels D g j L U p k)))
        (nativeKineticTestTwo c L (V (j+1) L)) := by
  obtain ⟨κ₀, hκ₀, hRow⟩ := selectedPositionUndividedTupleRow_kinetic_eq P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D R c T hz L hL _ _ _ κ hκ hκ₀' hSize I labels hDirs U _ hU hUV hIR Q V A Pr bs a Y
    hVac hYs hY
  have H := selectedPositionOrdinaryKineticTest_hasSum_untrimmedRows P i g j hz hL labels hDirs U
    hUV hIR hSize hVac hYs hY
  refine H.congr_fun fun r => ?_
  congr 1
  funext p
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (hRow i g j hz hL κ hκ hκ₀' hSize labels hDirs U hU p k).symm

end TiltedIsing.Impl.Reference.Packet7R1
