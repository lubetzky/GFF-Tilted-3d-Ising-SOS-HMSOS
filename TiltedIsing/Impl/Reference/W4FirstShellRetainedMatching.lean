-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthOneJointState
public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import TiltedIsing.Impl.Reference.PlaneRowCoordinates
public import TiltedIsing.Impl.Reference.C3SeedPinnedFourier
public import TiltedIsing.Impl.Reference.PlaneLineSpectrum
public import TiltedIsing.Impl.Reference.PlaneDerivativeFactor
import Mathlib.Tactic

/-! # Retained-coordinate matching of the first plane successor -/

public section

open Filter MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3

/-- The plane line pairing at the routed momentum of a retained antiperiodic mode is the raw torus
Fourier phase of the retained slot, with the colour sign. -/
theorem planeLinePairing_retainedMode (G : AdaptedInfraredCutoffData) (L : ℝ)
    (w : ℤˣ) (p : Bool) (n : ℤ × ℤ) (y : ℝ × ℝ) :
    planeLinePairing (packet7C3Parameters G) (planeHalf_pos G)
      (referenceWickCenterMomentum (jetLabelSign (packet7C3SeedJetLabel G w p) •
        (packet7C3Parameters G).modeMomentum L n)) y =
    referenceDensityTorusRawFourierPhase (packet7InitialRadius G / 2 * L) n
      (packet7C3RetainedPhaseSign (!p) • y) := by
  have hs : (packet7InitialRadius G / 2) ≠ 0 := (planeHalf_pos G).ne'
  rw [planeLinePairing_eq, planeSpectrumEquiv_apply, referenceWickAngularMomentum_center]
  have hch : (packet7C3Parameters G).chartInv (jetLabelSign (packet7C3SeedJetLabel G w p) •
      (packet7C3Parameters G).modeMomentum L n) =
      jetLabelSign (packet7C3SeedJetLabel G w p) • adaptedMode L n := by
    rw [← (packet7C3Parameters G).chartInv_modeMomentum L n]
    simp only [GMT20Parameters.chartInv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk,
      Prod.mk.injEq]
    constructor <;> ring
  rw [hch]
  have hj : jetLabelSign (packet7C3SeedJetLabel G w p) = -packet7C3RetainedPhaseSign (!p) := by
    cases p <;> simp [packet7C3SeedJetLabel, packet7C3RetainedPhaseSign, jetLabelSign,
      jetBlackLabel, jetWhiteLabel]
  rw [hj]
  simp only [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, adaptedMode,
    momentumPairing, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  push_cast
  field_simp
  ring

/-- The plane colour of a seed jet label is the colour of the retained slot. -/
theorem planeColourOfLabel_seedJetLabel (G : AdaptedInfraredCutoffData) (w : ℤˣ) (p : Bool) :
    planeColourOfLabel G (packet7C3SeedJetLabel G w p) = (decide (w = 1), !p) := by
  unfold planeColourOfLabel
  rw [seedJetLabel_chirality, seedJetLabel_colour]

/-- The plane leaf of a block, read at the routed momenta of retained antiperiodic modes in a
permuted order, is the permuted retained Fourier pairing of the block, with the derivative phase
factors, when the colours of the block match the permuted slot colours, and vanishes otherwise. -/
theorem planeColourLeaf_retainedMode (G : AdaptedInfraredCutoffData) (L : ℝ) {f : ℕ}
    (col : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : Fin f → List (Fin 2))
    (i : Fin f → Fin (irDim (packet7InitialRadius G) L)) (p : Fin f → Bool)
    (π : Equiv.Perm (Fin f)) :
    let c := packet7InitialRadius G
    let m k := (irEquiv c L).symm (i k)
    let α k := packet7C3SeedJetLabel G (m k).2 (p k)
    let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
    planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) G col U dirs (α ∘ π) (q ∘ π) =
      if col = (fun k => (decide ((m (π k)).2 = 1), !(p (π k)))) then
        planeJetPhaseFactor (c / 2 * L) (fun k => (m (π k)).1.val) (fun k => !(p (π k)))
            (fun k => (dirs k).map (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ)) *
          ∫ᵛ x, packet7C3RetainedFourierPhase (c / 2 * L) (fun k => (m (π k)).1.val)
            (fun k => !(p (π k))) x ∂[ContinuousLinearMap.mul ℝ ℂ; U]
      else 0 := by
  intro c m α q
  have hcol : (∀ x, planeColourOfLabel G ((α ∘ π) x) = col x) ↔
      col = (fun k => (decide ((m (π k)).2 = 1), !(p (π k)))) := by
    constructor
    · intro h
      funext x
      rw [← h x]
      exact planeColourOfLabel_seedJetLabel G _ _
    · intro h x
      rw [h]
      exact planeColourOfLabel_seedJetLabel G _ _
  unfold planeColourLeaf
  by_cases hc : col = (fun k => (decide ((m (π k)).2 = 1), !(p (π k))))
  · rw [if_pos (hcol.mpr hc), if_pos hc]
    unfold planeLatticeLeaf planeLeafSymbolTerm planeLeafReadout planeLeafPhase
    have hpair : ∀ (x : Fin f) (y : ℝ × ℝ), planeLinePairing (packet7C3Parameters G)
        (planeHalf_pos G) (referenceWickCenterMomentum (jetLabelSign ((α ∘ π) x) •
          (q ∘ π) x)) y =
        referenceDensityTorusRawFourierPhase (c / 2 * L) (m (π x)).1.val
          (packet7C3RetainedPhaseSign (!(p (π x))) • y) :=
      fun x y => planeLinePairing_retainedMode G L _ _ _ y
    congr 1
    · unfold planeJetPhaseFactor
      refine Finset.prod_congr rfl fun x _ => ?_
      simp only [planeDerivFactor, Sum.elim_inl, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      exact hpair x _
    · congr 1
      funext y
      rw [Fintype.prod_sum_type]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Sum.elim_inl]
      unfold packet7C3RetainedFourierPhase
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [hpair x]
  · rw [if_neg (fun h => hc (hcol.mp h)), if_neg hc]

/-- The native inverse area per leg and the one Haar area of a retained row of degree `n + 2`
combine to the physical degree factor over `(L²)^(n+1)`. -/
theorem retainedRowArea (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (n : ℕ) :
    let T := packet7InitialRadius G / 2 * L
    let a : ℂ := (Real.sqrt ((packet7InitialRadius G / 2)^3 *
      (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
    (a⁻¹ * ((T : ℂ)^2)⁻¹)^(n+2) * (T : ℂ)^2 =
      (packet7C3SeedPhysicalFactor G (n+2) : ℂ) * (((L : ℂ)^2)^(n+1))⁻¹ := by
  intro T a
  have h := packet7C3SeedRetainedArea_eq_physicalFactor G L hL (n+2)
  have hL' : ((L : ℂ)^2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
  have hpow : ((L : ℂ)^2)^(n+2) = ((L : ℂ)^2)^(n+1) * (L : ℂ)^2 := pow_succ _ _
  have h' : (a⁻¹ * ((T : ℂ)^2)⁻¹)^(n+2) * (T : ℂ)^2 * (((L : ℂ)^2)^(n+1) * (L : ℂ)^2) =
      (L : ℂ)^2 * (packet7C3SeedPhysicalFactor G (n+2) : ℂ) := by
    rw [← h, hpow]
    ring
  have hpn : (((L : ℂ)^2)^(n+1)) ≠ 0 := pow_ne_zero _ hL'
  generalize (a⁻¹ * ((T : ℂ)^2)⁻¹)^(n+2) * (T : ℂ)^2 = X at h' ⊢
  have hX : X * (((L : ℂ)^2)^(n+1)) = (packet7C3SeedPhysicalFactor G (n+2) : ℂ) :=
    mul_right_cancel₀ hL' (by linear_combination h')
  rw [← hX]
  field_simp

/-- The retained coordinate of a labelled plane row of degree `n + 2` is the colour sign, the inverse
power `(L²)^(n+1)`, and, on conserved signed mode momentum, the physical degree factor times the
signed permutation sum of the plane leaf symbols at the routed retained momenta; it vanishes on
nonconserved signed mode momentum. -/
theorem firstShellRow_retained_grid (G : AdaptedInfraredCutoffData) (L : ℝ)
    (hT : 0 < packet7InitialRadius G / 2 * L) {f n : ℕ} (hf : f = n + 2) (hfe : Even f)
    (col : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hn : u.card = n + 2)
    (i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L)) (p : Fin (n + 2) → Bool)
    (hu : ∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let a : ℂ := (Real.sqrt ((c / 2)^3 * (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
    let m k := (irEquiv c L).symm (i k)
    let α k := packet7C3SeedJetLabel G (m k).2 (p k)
    let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
    haveI : Fact (0 < T) := ⟨hT⟩
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a col dirs U) =
      (∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ)^2)^(n+1))⁻¹ *
        (if (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
            referenceDensityShellMomentum T (m k).1.val) = 0
          then (packet7C3SeedPhysicalFactor G (n+2) : ℂ) *
            ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
              planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) G col U dirs
                (fun x => α (π (Fin.cast hf x))) (fun x => q (π (Fin.cast hf x)))
          else 0) := by
  subst hf
  intro c T a m α q
  have : Fact (0 < T) := ⟨hT⟩
  have hL : 0 < L := by
    have hc : 0 < packet7InitialRadius G / 2 := planeHalf_pos G
    exact (mul_pos_iff_of_pos_left hc).mp hT
  by_cases hz : (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
      referenceDensityShellMomentum T (m k).1.val) = 0
  · rw [if_pos hz]
    rw [planeRow_coord_eq_fourierSum c L T hT a col dirs U u hn i p hu hz]
    have hA := retainedRowArea G L hL n
    simp only [] at hA
    have hsum : ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
        (if col = (fun k => (decide ((m k).2 = 1), !(p k))) ∘ π then
          planeJetPhaseFactor T (fun k => (m (π k)).1.val) (fun k => !(p (π k)))
              (fun k => (dirs k).map (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ)) *
            ∫ᵛ x, packet7C3RetainedFourierPhase T (fun k => (m (π k)).1.val)
              (fun k => !(p (π k))) x ∂[ContinuousLinearMap.mul ℝ ℂ; U]
        else 0) =
        ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
          planeColourLeaf (r := 0) (f := fun _ => n + 2) (v := 0) G col U dirs
            (fun x => α (π (Fin.cast rfl x))) (fun x => q (π (Fin.cast rfl x))) := by
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      exact (planeColourLeaf_retainedMode G L col U dirs i p π).symm
    rw [hsum]
    rw [show (a⁻¹ * ((T : ℂ)^2)⁻¹)^(n+2) * (T : ℂ)^2 * (∏ k, if p k then (1 : ℂ) else -1) *
        ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
          planeColourLeaf (r := 0) (f := fun _ => n + 2) (v := 0) G col U dirs
            (fun x => α (π (Fin.cast rfl x))) (fun x => q (π (Fin.cast rfl x))) =
        ((a⁻¹ * ((T : ℂ)^2)⁻¹)^(n+2) * (T : ℂ)^2) * (∏ k, if p k then (1 : ℂ) else -1) *
        ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
          planeColourLeaf (r := 0) (f := fun _ => n + 2) (v := 0) G col U dirs
            (fun x => α (π (Fin.cast rfl x))) (fun x => q (π (Fin.cast rfl x))) from rfl, hA]
    ring
  · rw [if_neg hz]
    rw [mul_zero]
    exact planeRow_coord_eq_zero_of_ne c L T hT a hfe col dirs U u hn i p hu hz

/-- Label form of `firstShellRow_retained_grid`: the retained coordinate of the row of a label of a
family of ordinary words of even degrees is the colour sign, the inverse power `(L²)^(n+1)`, and,
on conserved signed mode momentum, the physical degree factor times the plane label term of the
label at the routed retained momenta. -/
theorem firstShellRow_retained_label (G : AdaptedInfraredCutoffData) (L : ℝ)
    (hT : 0 < packet7InitialRadius G / 2 * L) {I : Type*} (deg : I → ℕ)
    (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (hfe : ∀ l, Even (deg l)) (l : I) {n : ℕ}
    (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hn : u.card = n + 2)
    (i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L)) (p : Fin (n + 2) → Bool)
    (hu : ∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let a : ℂ := (Real.sqrt ((c / 2)^3 * (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
    let m k := (irEquiv c L).symm (i k)
    let α k := packet7C3SeedJetLabel G (m k).2 (p k)
    let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
    haveI : Fact (0 < T) := ⟨hT⟩
    (basis (irDim c L)).coord u (nativeOrdinaryPairedJetWord c L T a (col l) (dirs l) (U l)) =
      (∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ)^2)^(n+1))⁻¹ *
        (if (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
            referenceDensityShellMomentum T (m k).1.val) = 0
          then (packet7C3SeedPhysicalFactor G (n+2) : ℂ) *
            planeLabelTerm G deg col dirs U (n+2) l α q
          else 0) := by
  intro c T a m α q
  have : Fact (0 < T) := ⟨hT⟩
  by_cases h : deg l = n + 2
  · have hg := firstShellRow_retained_grid G L hT h (hfe l) (col l) (dirs l) (U l) u hn i p hu
    simp only [] at hg
    unfold planeLabelTerm
    rw [dif_pos h]
    exact hg
  · have hcard : u.card ≠ deg l := fun h' => h (h'.symm.trans hn)
    rw [planeRow_coord_eq_zero_of_card_ne c L T a (col l) (dirs l) (U l) u hcard]
    unfold planeLabelTerm
    rw [dif_neg h]
    simp

/-- The signed-sum form of the retained-symbol identity of the first plane successor: at every
retained coordinate, the plane label terms of the successor, restricted to conserved signed mode
momentum and weighted by the physical degree factor, sum to the guarded symbol of the kernel. -/
@[expose] def FirstShellSignedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) :
    Prop := by
  classical
  exact let c := packet7InitialRadius G
  let C := (nativePositionTrackLabels B 1).2
  ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < c / 2 * L,
    ∀ (n : ℕ) (u : Finset (Fin (4 * irDim c L))) (hn : u.card = n + 2)
      (i : Fin (n + 2) → Fin (irDim c L)) (p : Fin (n + 2) → Bool),
      (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L 1 Z) =
        (basis _).coord u Z) →
      let m k := (irEquiv c L).symm (i k)
      let α k := packet7C3SeedJetLabel G (m k).2 (p k)
      let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
      HasSum (fun l => if (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
            referenceDensityShellMomentum (c / 2 * L) (m k).1.val) = 0
          then (packet7C3SeedPhysicalFactor G (n + 2) : ℂ) *
            planeLabelTerm G (C.degree 0) (C.colors 0) (C.directions 0) (V 0) (n + 2) l α q
          else 0)
        (if InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta G.shell.p α q k)
          then K.symbol (n + 1) α q else 0)

/-- With finite variation of the successor rows, the retained-symbol identity is equivalent to the
signed-sum identity. The colour signs and the divisor `(L²)^(n+1)` of the two sides agree exactly
at every `L > 0`. -/
theorem firstShellRetainedSymbols_iff_signedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p)
    (hfin : ∀ l, IsFiniteMeasure (V 0 l).variation) :
    FirstShellRetainedSymbols B G V K ↔ FirstShellSignedSums B G V K := by
  classical
  unfold FirstShellRetainedSymbols FirstShellSignedSums
  simp only []
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun L => ?_)
  refine forall_congr' fun hT => forall_congr' fun n => forall_congr' fun u =>
    forall_congr' fun hn => forall_congr' fun i => forall_congr' fun p => ?_
  refine imp_congr_right fun hu => imp_congr_right fun hMask => ?_
  have hL : 0 < L := (mul_pos_iff_of_pos_left (planeHalf_pos G)).mp hT
  have hc : (∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ)^2)^(n+1))⁻¹ ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
      (inv_ne_zero (pow_ne_zero _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))))
    split_ifs <;> norm_num
  have hrows : (fun l => (basis (irDim (packet7InitialRadius G) L)).coord u
      (nativePositionTorusTrackRow B G 1 L hT 0 V l)) =
      fun l => (∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ)^2)^(n+1))⁻¹ *
        (if (∑ k, packet7C3RetainedPhaseSign (!(p k)) • referenceDensityShellMomentum
            (packet7InitialRadius G / 2 * L)
            ((irEquiv (packet7InitialRadius G) L).symm (i k)).1.val) = 0
          then (packet7C3SeedPhysicalFactor G (n + 2) : ℂ) *
            planeLabelTerm G ((nativePositionTrackLabels B 1).2.degree 0)
              ((nativePositionTrackLabels B 1).2.colors 0)
              ((nativePositionTrackLabels B 1).2.directions 0) (V 0) (n + 2) l
              (fun k => packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2
                (p k))
              (fun k => packet7C3NativeModeMomentum G L
                (packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k),
                  ((irEquiv (packet7InitialRadius G) L).symm (i k)).1))
          else 0) := by
    funext l
    have : ∀ l, IsFiniteMeasure (V 0 l).variation := hfin
    exact firstShellRow_retained_label G L hT
      ((nativePositionTrackLabels B 1).2.degree 0) ((nativePositionTrackLabels B 1).2.colors 0)
      ((nativePositionTrackLabels B 1).2.directions 0) (V 0)
      (fun l => (nativePositionTrackLabels B 1).2.even 0 l) l u hn i p hu
  rw [hrows]
  exact hasSum_mul_left_iff hc

section Physical

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The ordinary plane words of the physical depth-zero seed: the sampled UV orders and the two
kinetic words, exactly as in the definition of `ordinaryUVDepthOneRead`. -/
@[expose] noncomputable def selectedOrdinaryUVSeedWords
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) :
    NativePositionWords nativePositionOrdinaryTrackSeedLabels.2 :=
  let G := packet7C3SelectedChart P i
  let Q := packet7C3Parameters G
  let t := packet7InitialRadius G / 2
  let a := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let kin := fun ω : ℤˣ =>
    (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0
        (nativeStepRatio G g 0) ω q))).map nativeCenteredKineticPositions
  Fin.cases (nativeCenteredZeroMeasure (nativeStepRatio G g 0) (g / (Q.discriminant : ℂ))
    (selectedOrdinaryUVOrders P i) kin) (fun _ e => PEmpty.elim e)

/-- The first plane successor of the physical seed. -/
@[expose] noncomputable def selectedOrdinaryUVFirstSuccessor
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) :
    NativePositionWords (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2 :=
  nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels (packet7C3SelectedChart P i) g 1 0
    (selectedOrdinaryUVSeedWords P i g) 1

/-- On the physical seed, the depth-one masked read is the retained-symbol identity of the first
plane successor and the selected `bulk` at one. -/
theorem ordinaryUVDepthOneRead_iff_physicalRetainedSymbols
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) :
    ordinaryUVDepthOneRead P i g ↔
      FirstShellRetainedSymbols nativePositionOrdinaryTrackSeedLabels (packet7C3SelectedChart P i)
        (selectedOrdinaryUVFirstSuccessor P i g)
        (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1) :=
  ordinaryUVDepthOneRead_iff_retainedSymbols P i g (selectedOrdinaryUVSeedWords P i g) rfl

/-- With finite variation of the rows of the first plane successor, the depth-one masked read is
the signed-sum identity. -/
theorem ordinaryUVDepthOneRead_iff_physicalSignedSums
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hfin : ∀ l, IsFiniteMeasure (selectedOrdinaryUVFirstSuccessor P i g 0 l).variation) :
    ordinaryUVDepthOneRead P i g ↔
      FirstShellSignedSums nativePositionOrdinaryTrackSeedLabels (packet7C3SelectedChart P i)
        (selectedOrdinaryUVFirstSuccessor P i g)
        (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1) :=
  (ordinaryUVDepthOneRead_iff_physicalRetainedSymbols P i g).trans
    (firstShellRetainedSymbols_iff_signedSums _ _ _ _ hfin)

end Physical

end TiltedIsing.Impl.Reference.Packet7R1
