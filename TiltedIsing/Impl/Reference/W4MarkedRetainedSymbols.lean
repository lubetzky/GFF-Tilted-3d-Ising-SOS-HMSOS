-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4SectorOneCoordinateRead
public import TiltedIsing.Impl.Reference.W4MarkedRowRetainedLabel
public import TiltedIsing.Impl.Reference.W4DepthOneJointState
import TiltedIsing.Impl.Reference.PlaneTargetCoordinates
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.Reference.PositionWordSupport
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.Reference.ReceivingRows
import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Tactic

/-! # The marked retained-symbol identity

`FirstShellMarkedRetainedSymbols` is the sector-one analogue of `FirstShellRetainedSymbols`: at every
retained coordinate of exterior degree `n + 2` the sector-one rows of the plane successor sum to the
guarded symbol of the marked kernel minus the coordinate of the subtracted unit contact.
`firstShellMarkedRead_of_retainedSymbols` lifts it to all coordinates (the degree below two and the
non-`φ` coordinates vanish on both sides) and
`packet7W4_sectorOneCoordinateRead_of_retainedSymbols` instantiates it at the marked flow and the
sector-one target `targetS`.  The retained-symbol identity itself is the new marked chain. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Marked retained-symbol identity.**  Sector-one rows of the plane successor `V`, summed over
labels at a retained coordinate of exterior degree `n + 2`, equal the guarded symbol of the kernel
`K` minus `a` times the coordinate of the contact `X`. -/
def FirstShellMarkedRetainedSymbols
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) (a : ℂ)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L)) : Prop := by
  classical
  exact let c := packet7InitialRadius G
  ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c / 2 * L,
    ∀ (n : ℕ) (u : Finset (Fin (4 * irDim c L))) (hn : u.card = n + 2)
      (i : Fin (n + 2) → Fin (irDim c L)) (p : Fin (n + 2) → Bool),
      (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L 1 Z) =
        (basis _).coord u Z) →
      let m k := (irEquiv c L).symm (i k)
      let α k := packet7C3SeedJetLabel G (m k).2 (p k)
      let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
      HasSum (fun l => (basis _).coord u (nativePositionTorusTrackRow B G 1 L hT 1 V l))
        ((∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ) ^ 2) ^ (n + 1))⁻¹ *
          (if InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta G.shell.p α q k)
           then K.symbol (n + 1) α q else 0) - a * (basis _).coord u (X L))

private theorem exists_retained_data {m : ℕ} (u : Finset (Fin (4 * m)))
    (hPhi : ∀ l ∈ u, InPhiBlock l) (h2 : 2 ≤ u.card) :
    ∃ (n : ℕ) (hn : u.card = n + 2) (i : Fin (n + 2) → Fin m) (p : Fin (n + 2) → Bool),
      ∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k) := by
  classical
  refine ⟨u.card - 2, by omega, ?_⟩
  have hn : u.card = (u.card - 2) + 2 := by omega
  refine ⟨fun k => ⟨(u.orderEmbOfFin hn k).val / 2, ?_⟩,
    fun k => decide ((u.orderEmbOfFin hn k).val % 2 = 1), fun k => ?_⟩
  · have hmem : u.orderEmbOfFin hn k ∈ u := Finset.orderEmbOfFin_mem u hn k
    have hk := hPhi _ hmem
    simp only [InPhiBlock] at hk
    omega
  · apply Fin.ext
    simp only [phiIdx, Fin.val_mk]
    have hmod := Nat.mod_two_eq_zero_or_one (u.orderEmbOfFin hn k).val
    rcases hmod with hmod | hmod <;> simp [hmod] <;> omega

/-- **Marked read from the marked retained-symbol identity.**  If the contact `X` has vanishing
coordinates off the diagonal pairs `{φ⁻_a, φ⁺_a}`, then the retained-symbol identity gives the
masked coordinate read of the sector-one rows against `calibratedAntiperiodization K - a • X`. -/
theorem firstShellMarkedRead_of_retainedSymbols
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) (a : ℂ)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L))
    (hX : ∀ (L : ℝ) (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))),
      (∀ x : Fin (irDim (packet7InitialRadius G) L), u ≠ {phiIdx x false, phiIdx x true}) →
        (basis (irDim (packet7InitialRadius G) L)).coord u (X L) = 0)
    (hS : FirstShellMarkedRetainedSymbols B G V K a X) :
    ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ u : Finset (Fin (4 * irDim (packet7InitialRadius G) L)),
        (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1 Z) =
          (basis _).coord u Z) →
        HasSum (fun l => (basis _).coord u (nativePositionTorusTrackRow B G 1 L hT 1 V l))
          ((basis _).coord u (packet7C3CalibratedAntiperiodization G L K - a • X L)) := by
  classical
  unfold FirstShellMarkedRetainedSymbols at hS
  filter_upwards [hS] with L hS
  intro hT u hMask
  letI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
  have hrows0 (hz : ∀ l, (basis (irDim (packet7InitialRadius G) L)).coord u
      (nativePositionTorusTrackRow B G 1 L hT 1 V l) = 0)
      (htarget : (basis (irDim (packet7InitialRadius G) L)).coord u
        (packet7C3CalibratedAntiperiodization G L K - a • X L) = 0) :
      HasSum (fun l => (basis (irDim (packet7InitialRadius G) L)).coord u
        (nativePositionTorusTrackRow B G 1 L hT 1 V l))
        ((basis (irDim (packet7InitialRadius G) L)).coord u
          (packet7C3CalibratedAntiperiodization G L K - a • X L)) := by
    rw [htarget]
    simpa only [hz] using hasSum_zero
  have hpair : ∀ x : Fin (irDim (packet7InitialRadius G) L), u ≠ {phiIdx x false, phiIdx x true} ∨
      (u.card = 2 ∧ ∀ l ∈ u, InPhiBlock l) := by
    intro x
    by_cases h : u = {phiIdx x false, phiIdx x true}
    · right
      subst h
      refine ⟨Finset.card_pair (phiIdx_false_lt_true x).ne, ?_⟩
      intro l hl
      have hx := x.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;>
        simp only [InPhiBlock, phiIdx] <;> split_ifs <;> simp <;> omega
    · exact Or.inl h
  by_cases hsmall : u.card < 2
  · refine hrows0 (fun l => ?_) ?_
    · have hf : 2 ≤ (nativePositionTrackLabels B 1).2.degree 1 l := by
        obtain ⟨k, hk⟩ := (nativePositionTrackLabels B 1).2.even 1 l
        have := (nativePositionTrackLabels B 1).2.positive 1 l
        omega
      exact nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne _ _ _ _ _ _ _ (by omega)
    · rw [map_sub, map_smul, packet7C3CalibratedAntiperiodization_coord_eq_zero_of_card_lt G L K u
        hsmall, hX L u (fun x => (hpair x).resolve_right (by omega)), smul_zero, sub_zero]
  · by_cases hPhi : ∀ l ∈ u, InPhiBlock l
    · obtain ⟨n, hn, i, p, hu⟩ := exists_retained_data u hPhi (by omega)
      have hSym := hS hT n u hn i p hu hMask
      rw [map_sub, map_smul, packet7C3CalibratedAntiperiodization_coord G L K u hn i p hu,
        smul_eq_mul]
      exact hSym
    · refine hrows0 (fun l => ?_) ?_
      · rw [nativePositionTorusTrackRow, coord_nativeSuccessorPairedJetWord]
        exact nativeSuccessorPairedJetCoord_eq_zero_of_not_all_phi _ _ _ _ u hPhi _ _ _
      · have htargetPhi : ∃ s ∈ u, ∀ (i : Fin (irDim (packet7InitialRadius G) L)) (p : Bool),
            phiIdx i p ≠ s := by
          push Not at hPhi
          obtain ⟨s, hs, hsPhi⟩ := hPhi
          refine ⟨s, hs, fun i p hEq => hsPhi ?_⟩
          rw [← hEq]
          have hi := i.isLt
          cases p <;> simp only [InPhiBlock, phiIdx, Fin.val_mk, Bool.false_eq_true,
            ite_false, ite_true] <;> omega
        rw [map_sub, map_smul, packet7C3CalibratedAntiperiodization_coord_eq_zero_of_not_phi
          G L K u htargetPhi, hX L u (fun x => (hpair x).resolve_right (fun h => hPhi h.2)),
          smul_zero, sub_zero]

private theorem coord_localQuadratic_diag' (c L : ℝ) (w : ℤˣ) (u : Finset (Fin (4*irDim c L))) :
    (basis _).coord u (localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0))) =
      ((L : ℂ)^2)⁻¹ * ∑ i : IRPair c L, (if i.2 = w then -1 else 0) *
        (basis _).coord u (phi false (irEquiv c L i) * phi true (irEquiv c L i)) := by
  classical
  simp only [localQuadratic, map_smul, smul_eq_mul, map_sum]
  congr 1
  rw [← Finset.sum_coe_sort (irModes c L), ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [phiMode, dite_eq_left i.1.2, phi, gen_anticomm (phiIdx _ true), map_neg]
  split_ifs <;> simp

private theorem coord_phi_pair (c L : ℝ) (x : Fin (irDim c L)) (u : Finset (Fin (4 * irDim c L))) :
    (basis (irDim c L)).coord u (phi false x * phi true x) =
      if u = {phiIdx x false, phiIdx x true} then 1 else 0 := by
  classical
  have h : phi false x * phi true x = basis (irDim c L) {phiIdx x false, phiIdx x true} :=
    (basis_pair (phiIdx_false_lt_true x)).symm
  rw [h]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

/-- The unit contact has vanishing coordinates off the diagonal pairs `{φ⁻_x, φ⁺_x}`. -/
theorem coord_nativeSourceUnit_eq_zero_of_not_pair (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (h : ∀ x : Fin (irDim (packet7InitialRadius D) L), u ≠ {phiIdx x false, phiIdx x true}) :
    (basis (irDim (packet7InitialRadius D) L)).coord u (nativeSourceUnit D g w L j) = 0 := by
  classical
  unfold nativeSourceUnit
  rw [map_smul, smul_eq_mul, coord_localQuadratic_diag']
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_))
  rw [coord_phi_pair, if_neg (h _), mul_zero]

/-- **Marked signed-sum identity** (plane Wick rows rooted at the marked slot): at a retained
coordinate of degree `n + 2`, the plane label terms of the sector-one family pushed forward to the
fermion slots, restricted to conserved signed mode momentum and weighted by the physical degree
factor, sum to the guarded symbol of the marked kernel `K` minus `a` times the coordinate of the
contact `X`, normalized by the colour sign and the power `(L²)^(n+1)`. -/
def FirstShellMarkedSignedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) (a : ℂ)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L)) : Prop := by
  classical
  exact let c := packet7InitialRadius G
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
            planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
              (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
              (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
              (fun l => (V 1 l).map
                (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
              (n + 2) l α q
          else 0)
        ((if InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta G.shell.p α q k)
            then K.symbol (n + 1) α q else 0) -
          (∏ k, if p k then (1 : ℂ) else -1) * ((L : ℂ) ^ 2) ^ (n + 1) * a *
            (basis _).coord u (X L))

/-- With finite variation of the sector-one rows, the marked retained-symbol identity follows from
the marked signed-sum identity.  The colour signs and the divisor `(L²)^(n+1)` of the two sides
agree exactly at every `L > 0`. -/
theorem firstShellMarkedRetainedSymbols_of_signedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) (a : ℂ)
    (X : (L : ℝ) → Alg (irDim (packet7InitialRadius G) L))
    (hfin : ∀ l, IsFiniteMeasure (V 1 l).variation)
    (hS : FirstShellMarkedSignedSums B G V K a X) :
    FirstShellMarkedRetainedSymbols B G V K a X := by
  classical
  unfold FirstShellMarkedRetainedSymbols
  unfold FirstShellMarkedSignedSums at hS
  filter_upwards [hS] with L hS
  intro hT n u hn i p hu hMask
  have hL : 0 < L := (mul_pos_iff_of_pos_left (planeHalf_pos G)).mp hT
  have hsq : (∏ k, if p k then (1 : ℂ) else -1) * (∏ k, if p k then (1 : ℂ) else -1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => by split_ifs <;> norm_num
  have hLn : (((L : ℂ) ^ 2) ^ (n + 1))⁻¹ * ((L : ℂ) ^ 2) ^ (n + 1) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')))
  have hrows : (fun l => (basis (irDim (packet7InitialRadius G) L)).coord u
      (nativePositionTorusTrackRow B G 1 L hT 1 V l)) =
      fun l => ((∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ)^2)^(n+1))⁻¹) *
        (if (∑ k, packet7C3RetainedPhaseSign (!(p k)) • referenceDensityShellMomentum
            (packet7InitialRadius G / 2 * L)
            ((irEquiv (packet7InitialRadius G) L).symm (i k)).1.val) = 0
          then (packet7C3SeedPhysicalFactor G (n + 2) : ℂ) *
            planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
              (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
              (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
              (fun l => (V 1 l).map
                (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
              (n + 2) l
              (fun k => packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2
                (p k))
              (fun k => packet7C3NativeModeMomentum G L
                (packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k),
                  ((irEquiv (packet7InitialRadius G) L).symm (i k)).1))
          else 0) := by
    funext l
    exact firstShellMarkedRow_retained_label B G L hT V hfin l u hn i p hu
  rw [hrows]
  have h := (hS hT n u hn i p hu hMask).mul_left
    ((∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ)^2)^(n+1))⁻¹)
  convert h using 1
  generalize (∏ k, if p k then (1 : ℂ) else -1) = σ at hsq ⊢
  generalize ((L : ℂ) ^ 2) ^ (n + 1) = D at hLn ⊢
  generalize (if InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta G.shell.p
    (fun k => packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k))
    (fun k => packet7C3NativeModeMomentum G L
      (packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k),
        ((irEquiv (packet7InitialRadius G) L).symm (i k)).1)) k)
    then K.symbol (n + 1) _ _ else 0) = S
  linear_combination (a * (basis _).coord u (X L) * D * D⁻¹) * hsq + (a * (basis _).coord u (X L)) * hLn

/-- **`Packet7W4SectorOneCoordinateRead` from the marked retained-symbol identity** at the marked
flow `markedFlow … 1`, the plane words `b₀ • Y` of the centered plane track, the density of the
target `targetS` and the unit contact `nativeSourceUnit`. -/
theorem packet7W4_sectorOneCoordinateRead_of_retainedSymbols
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hS : let G := packet7C3SelectedChart P i
      let B := Packet7W1SelectedCombinedBase G 1
      let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
      let Y := nativePositionShellRowsP B.2 nativePositionLocalWordLabels G g 0
        (packet7W1SelectedCombinedPlaneSeed G g 1 (packet7W4OrdinaryZeroWords P i g))
        (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
          (nativePositionPrescribedContacts G g 1 1 0) (fun _ _ => 0))
      FirstShellMarkedRetainedSymbols B G (fun m k => b₀ • Y m k)
        (markedFlow G (selectedOrdinaryUVEndpoint P i) (markedUVRaw G) g 1 1)
        (packet7C3ComplexOutgoingDensity G g 1 1) (fun L => nativeSourceUnit G g 1 L 1)) :
    Packet7W4SectorOneCoordinateRead P i g := by
  unfold Packet7W4SectorOneCoordinateRead
  dsimp only at hS ⊢
  filter_upwards [firstShellMarkedRead_of_retainedSymbols _ _ _ _ _ _
    (fun L u h => coord_nativeSourceUnit_eq_zero_of_not_pair _ g 1 L 1 u h) hS] with L hL
  intro hT u hu
  have h1 := hL hT u hu
  have e : targetS (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) (markedUVRaw
      (packet7C3SelectedChart P i)) g 1 0 L 1 =
      packet7C3CalibratedAntiperiodization (packet7C3SelectedChart P i) L
        (markedFlow (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i)
          (markedUVRaw (packet7C3SelectedChart P i)) g 1 1) -
      packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 1 1 •
        nativeSourceUnit (packet7C3SelectedChart P i) g 1 L 1 := by
    simp [targetS]
  rw [e]
  exact h1

/-- **The marked signed-sum identity at the selected data**: the plane Wick rows of the centered
plane track scaled by the initial outgoing density, against the symbol of `markedFlow … 1` and the
unit contact scaled by the outgoing density of depth one.  This is the statement left open. -/
def Packet7W4SectorOneSignedSums (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let G := packet7C3SelectedChart P i
  let B := Packet7W1SelectedCombinedBase G 1
  let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
  let Y := nativePositionShellRowsP B.2 nativePositionLocalWordLabels G g 0
    (packet7W1SelectedCombinedPlaneSeed G g 1 (packet7W4OrdinaryZeroWords P i g))
    (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
      (nativePositionPrescribedContacts G g 1 1 0) (fun _ _ => 0))
  FirstShellMarkedSignedSums B G (fun m k => b₀ • Y m k)
    (markedFlow G (selectedOrdinaryUVEndpoint P i) (markedUVRaw G) g 1 1)
    (packet7C3ComplexOutgoingDensity G g 1 1) (fun L => nativeSourceUnit G g 1 L 1)

/-- **`Packet7W4SectorOneCoordinateRead` from the marked signed-sum identity.**  Every complex
vector measure has finite variation, so no finiteness hypothesis on the rows is needed. -/
theorem packet7W4_sectorOneCoordinateRead_of_signedSums
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hS : Packet7W4SectorOneSignedSums P i g) :
    Packet7W4SectorOneCoordinateRead P i g :=
  packet7W4_sectorOneCoordinateRead_of_retainedSymbols P i g
    (firstShellMarkedRetainedSymbols_of_signedSums _ _ _ _ _ _
      (fun l => complexMeasure_isFiniteMeasure_variation _) hS)

/-- **Producer form of the marked signed-sum identity**: small members, the guards of the ordinary
read, every chart and every `g` with the depth-zero `Prefix`.  This is the exact remaining
estimate of `Packet7W4SectorOneRows`. -/
def Packet7W4SectorOneSignedSumsProducer (support : ℝ) : Prop :=
  ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
    (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ ε₀ r₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ ∀ (R ε : ℝ), R ≤ r₀ → ε ≤ ε₀ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        Prefix (packet7C3SelectedChart P i) R ε g 0 → Packet7W4SectorOneSignedSums P i g

/-- The signed-sum producer gives the coordinate producer. -/
theorem packet7W4_sectorOneCoordinateProducer_of_signedSumsProducer (support : ℝ)
    (h : Packet7W4SectorOneSignedSumsProducer support) :
    Packet7W4SectorOneCoordinateProducer support := by
  obtain ⟨S, hS, H⟩ := h
  refine ⟨S, hS, fun W s b P hs => ?_⟩
  obtain ⟨ε₀, r₀, hε, hr, H'⟩ := H W s b P hs
  exact ⟨ε₀, r₀, hε, hr, fun R ε hRr hεε i g hpre =>
    packet7W4_sectorOneCoordinateRead_of_signedSums P i g (H' R ε hRr hεε i g hpre)⟩

/-- **W4: the depth-zero instance from the marked signed-sum producer.**  Same conclusion as
`packet7W4_selectedPhysicalAtDepthZero_of_remaining_v6`, with the coordinate producer replaced by
the signed-sum producer `Packet7W4SectorOneSignedSumsProducer`. -/
theorem packet7W4_selectedPhysicalAtDepthZero_of_remaining_v7
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hProd : Packet7W4SectorOneSignedSumsProducer support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ ε₀ r₀ Q₀ κ₀ B₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ 0 ≤ Q₀ ∧ 0 < κ₀ ∧ 0 ≤ B₀ ∧
      ∀ (R ε κ e Q B C : ℝ) (hκ : 0 < κ), 0 ≤ C → 0 < R → 0 < ε →
        R ≤ r₀ → ε ≤ ε₀ → κ ≤ κ₀ → Q₀ ≤ Q → B₀ ≤ B →
        R ≤ (packet7R1NativeFirstInput_coefficientLiftAt P).choose → C * R ≤ e →
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
        (∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
          Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
          Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g)
            (packet7W4OrdinaryZeroWords P i g.1)) →
        Packet7W4DepthZeroWords P i R ε κ ρ seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V →
        Packet7W4FullTransferRead P i R ε seedT →
        Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ.le seedT
          (fun z => packet7W4OrdinaryZeroWords P i z.1) U V :=
  packet7W4_selectedPhysicalAtDepthZero_of_remaining_v6 support hsupport hPrinted
    (packet7W4_sectorOneCoordinateProducer_of_signedSumsProducer support hProd)

end TiltedIsing.Impl.Reference.Packet7R1
