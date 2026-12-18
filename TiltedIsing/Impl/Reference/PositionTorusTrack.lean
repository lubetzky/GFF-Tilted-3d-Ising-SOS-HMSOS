-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellStepReads
public import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import Mathlib.Tactic

/-! # The recursive native torus track and its receiving rows

The torus shell changes the word labels at every depth, so the track is
carried by the iterated shell labels. The track is the iterate of the
native torus shell from a supplied seed at physical depth `j₀`; its rows
are the restored exterior words of the stored position measures. The
receiving rows of the seed propagate to every depth along which the
incoming family satisfies the size bounds and the run guards consumed by
the one-step identity `selectedPositionTorusShellRows_succ_maskedReads`. -/

public section

open Filter
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The word labels of the torus track: the seed labels, followed by the
iterated shell labels with the local contact labels. -/
@[expose] noncomputable def nativePositionTrackLabels
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) :
    ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I
  | 0 => base
  | k+1 => ⟨fun m => NativePositionShellLabel (nativePositionTrackLabels base k).2
      (C := NativePositionLocalLabel) m,
    nativePositionShellWordLabels (nativePositionTrackLabels base k).2 nativePositionLocalWordLabels⟩

/-- Every track label carries at most two derivatives per occurrence when
the seed labels do. -/
theorem nativePositionTrackLabels_directions_length_le_two
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (hBase : ∀ m i k, (base.2.directions m i k).length ≤ 2) :
    ∀ j m i k, ((nativePositionTrackLabels base j).2.directions m i k).length ≤ 2
  | 0 => hBase
  | j+1 => nativePositionShellWordLabels_directions_length_le_two _ _
      (nativePositionTrackLabels_directions_length_le_two base hBase j)
      nativePositionLocalWordLabels_directions_length_le_two

/-- One step of the native torus track at physical depth `j₀ + j`. At a
nonpositive period, where no torus is defined, the value is zero. -/
@[expose] noncomputable def nativePositionTorusTrackShell
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j₀ j : ℕ) (L : ℝ)
    (U : NativePositionWords (nativePositionTrackLabels base j).2) :
    NativePositionWords (nativePositionTrackLabels base (j+1)).2 :=
  if hT : 0 < packet7InitialRadius D / 2 * L then
    haveI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨hT⟩
    haveI : Fact (0 < ((2 : ℝ)^(j₀+j))⁻¹ * (packet7InitialRadius D / 2 * L)) :=
      ⟨mul_pos (by positivity) hT⟩
    nativePositionShellRowsT_withContacts (nativePositionTrackLabels base j).2 D g (j₀+j) L U
  else 0

/-- The native torus track from a seed at physical depth `j₀`. -/
@[expose] noncomputable def nativePositionTorusTrack
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j₀ : ℕ)
    (seed : ℝ → NativePositionWords base.2) (j : ℕ) :
    ℝ → NativePositionWords (nativePositionTrackLabels base j).2 :=
  nativeJetRecursiveTrack (Pair := fun j _ => NativePositionWords (nativePositionTrackLabels base j).2)
    seed (nativePositionTorusTrackShell base D g j₀) j

/-- The row of a track label: its restored exterior word. -/
@[expose] noncomputable def nativePositionTorusTrackRow
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
    (j : ℕ) (L : ℝ) (hT : 0 < packet7InitialRadius D / 2 * L) (m : Fin 2)
    (U : NativePositionWords (nativePositionTrackLabels base j).2)
    (l : (nativePositionTrackLabels base j).1 m) : Alg (irDim (packet7InitialRadius D) L) :=
  haveI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨hT⟩
  nativeSuccessorPairedJetWord (packet7InitialRadius D) L (packet7InitialRadius D / 2 * L)
    (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    ((nativePositionTrackLabels base j).2.colors m l)
    ((nativePositionTrackLabels base j).2.directions m l) (U m l)

/-- The native targets at physical depth `j₀ + j`: the shell input in the
ordinary sector and the one-source potential in the source sector. -/
@[expose] noncomputable def nativePositionTorusTrackTarget
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j₀ j : ℕ) (L : ℝ) (m : Fin 2) :
    Alg (irDim (packet7InitialRadius D) L) :=
  if m = 0 then
    gmt20NativeShellInput (packet7C3Parameters D) (packet7InitialRadius D) L
      (nativeStepRatio D g (j₀+j))
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian g (j₀+j) L)
  else
    gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian g w w (j₀+j) L

/-- The size bounds and run guards consumed by one torus shell step at
physical depth `j₀ + j`, for an incoming family `U` of the track: the
step ratio, and eventually in the period the period guard, the ultraviolet
and vacuum guards, scalar-logarithm summability, and on the activity range
of the step constants `θ Γ κ₀` finite spatial moments, finite incoming
prices and masses, small ordinary activity, and finite outgoing row
masses in both sectors. -/
@[expose] def NativePositionTorusTrackBoundsAt
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (θ Γ κ₀ : ℝ) (j₀ j : ℕ)
    (U : ℝ → NativePositionWords (nativePositionTrackLabels base j).2) : Prop :=
  let p := j₀ + j
  let c := packet7InitialRadius D
  let R := ((2 : ℝ)^p)⁻¹
  let labels := (nativePositionTrackLabels base j).2
  let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g p)⁻¹
  ‖nativeStepRatio D g p‖ ≤ 1/2 ∧
  ∀ᶠ L : ℝ in atTop, 0 < L ∧
    ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
    let T := c/2*L
    1 ≤ T ∧
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
    (∀ k < p + 1, nativeReceivingVacuum D g L k ≠ 0) ∧
    Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L p)
      (substitute (gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g p)
        (V p L))) n)‖) ∧
    ∃ κ a₀ A ρ ρ' : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 0 < a₀ ∧ 0 < A ∧ a₀ + A/4 ≤ A ∧
      Γ ≤ (A/4)^2 ∧ a₀ + 4 * Real.sqrt Γ ≤ A ∧ 0 < ρ ∧ 0 < ρ' ∧
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U L n i).variation) < ⊤) ∧
      (∀ n, (∑' i, nativeJetMass T κ A R R (labels.directions n i)
        (d n ^ (labels.degree n i/2) • U L n i)) < ⊤) ∧
      ENNReal.ofReal θ * (∑' i, nativeJetMass T κ A R R (labels.directions 0 i)
        (d 0 ^ (labels.degree 0 i/2) • U L 0 i)) ≤ 1/2 ∧
      (∀ n, nativeJetFamilyMass (labels.degree n) T κ ρ' R R (labels.directions n) (U L n) < ⊤) ∧
      (∀ n, nativeJetFamilyMass (new.degree n) T κ ρ (R/2) (R/2) (new.directions n)
        (nativePositionShellRowsT_withContacts labels D g p L (U L) n) < ⊤)

/-- Absolute summability of the masked coordinates of a family of finite
mass. -/
private theorem summable_maskedCoord_of_mass {I : Type*} {m : ℕ} (f : I → ℕ)
    (hf : ∀ l, 0 < f l) (c L T κ ρ r : ℝ) (j : ℕ)
    [Fact (0 < T)] [Fact (0 < r*T)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hr : 0 < r) (a : ℂ)
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hdirs : ∀ l i, (dirs l i).length ≤ 2)
    (U : ∀ l, MeasureTheory.VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hMass : nativeJetFamilyMass f T κ ρ r r dirs U < ⊤) (v : Finset (Fin (4*irDim c L))) :
    Summable fun l => ‖(basis _).coord v (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l)))‖ := by
  obtain ⟨μ, -, hcoord⟩ := coord_receivingProjection c L j v
  simp only [hcoord, norm_mul]
  refine Summable.mul_left _ ?_
  rcases v.eq_empty_or_nonempty with rfl | hv
  · refine summable_of_ne_finset_zero (s := ∅) fun l _ => ?_
    rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a _ _ _
      (by simpa using (hf l).ne), norm_zero]
  · have (l : I) : MeasureTheory.IsFiniteMeasure (U l).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ r r hκ hρ hr (hf l) (dirs l) (U l)
        ((ENNReal.le_tsum l).trans_lt hMass)
    simpa only [coord_nativeSuccessorPairedJetWord] using
      summable_norm_nativeSuccessorPairedJetCoord_of_mass f c L T κ ρ r r hκ hρ hr a v hv β dirs
        hdirs U hMass

/-- **Receiving rows along the native torus track.** There are step
constants such that, for every coupling in a disc, every seed at physical
depth `j₀` whose labels carry at most two derivatives per occurrence and
whose rows have the receiving readout of the native targets, the track
has the receiving readout of the native targets at every depth `j` for
which the size bounds and run guards
`NativePositionTorusTrackBoundsAt` hold at all earlier depths. This is a
conditional helper: the bounds are dependencies, not consequences. -/
theorem selectedPositionTorusTrack_receivingRows_of_bounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : ℝ → NativePositionWords base.2), ‖g‖ < δ →
      let D := packet7C3SelectedChart M i
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
        (nativePositionTorusTrackTarget D g w j₀) 0 seed →
      ∀ j, (∀ k < j, NativePositionTorusTrackBoundsAt base D g θ Γ κ₀ j₀ k
          (nativePositionTorusTrack base D g j₀ seed k)) →
        Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
          (nativePositionTorusTrackTarget D g w j₀) j (nativePositionTorusTrack base D g j₀ seed j) := by
  obtain ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, hStepThm⟩ := selectedPositionTorusShellRows_succ_maskedReads M
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g w j₀ base seed hg D hBase hSeed j hBounds
  have hc : 0 < packet7InitialRadius D := packet7Radius_pos D
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  let row := nativePositionTorusTrackRow base D
  let target := nativePositionTorusTrackTarget D g w j₀
  let track := nativePositionTorusTrack base D g j₀ seed
  let Inv : ∀ j, (ℝ → NativePositionWords (nativePositionTrackLabels base j).2) → Prop :=
    fun j U => U = track j ∧ Packet7R1LatticeReceivingRows D (fun j => j₀ + j) row target j U
  let guard : ℕ → Prop := fun k =>
    ∀ k' < k, NativePositionTorusTrackBoundsAt base D g θ Γ κ₀ j₀ k' (track k')
  have key := nativeJetRecursiveTrack_invariant_of_seed_and_step
    (Pair := fun j _ => NativePositionWords (nativePositionTrackLabels base j).2) Inv guard seed
    (nativePositionTorusTrackShell base D g j₀) (fun _ => ⟨rfl, hSeed⟩) ?_ j
    (fun k hk k' hk' => hBounds k' (by omega))
  · exact key.2
  -- the step
  rintro k U hGuard ⟨rfl, hRows⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨hz, hEv⟩ := hGuard (k+1) le_rfl k (Nat.lt_succ_self k)
  filter_upwards [hRows, hEv] with L hRowsL hBdL
  obtain ⟨hL, hBdL⟩ := hBdL
  intro hT m read hread
  let p := j₀ + k
  let c := packet7InitialRadius D
  let R := ((2 : ℝ)^p)⁻¹
  have i1 : Fact (0 < c/2*L) := ⟨hT⟩
  have i2 : Fact (0 < R*(c/2*L)) := ⟨mul_pos (by positivity) hT⟩
  have i3 : Fact (0 < (R/2)*(c/2*L)) := ⟨mul_pos (by positivity) hT⟩
  obtain ⟨hT1, hUV, hVac, hLog, κ, a₀, A, ρ, ρ', hκ, hκc, ha₀, hA, hRes, hGram, hRes', hρ, hρ',
    hSpatial, hPrice, hSmall, hInc, hOut⟩ := hBdL
  let labels := (nativePositionTrackLabels base k).2
  have hR : 0 < R := by positivity
  have hYs (n : Fin 2) (v : Finset (Fin (4*irDim c L))) :=
    summable_maskedCoord_of_mass (labels.degree n) (labels.positive n) c L (c/2*L) κ ρ' R p
      hκ.le hρ' hR (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      (labels.colors n) (labels.directions n) (hDirs k n) (track k L n) (hInc n) v
  have hY (n : Fin 2) (v : Finset (Fin (4*irDim c L))) :=
    hasSum_maskedCoord_of_maskedReads c L p (row k L hT n (track k L)) (target k L n)
      (hRowsL hT n) v
  have H := hStepThm i g w p hg hz hL κ hκ hκc labels (track k L) a₀ A ha₀ hA hRes hGram hRes'
    (hDirs k) hSpatial hPrice hSmall ρ hρ (hOut 0) (hOut 1) hT1 hUV hVac hLog
    (hYs 0) (hY 0) (hYs 1) (hY 1)
  have hShell : nativePositionTorusTrackShell base D g j₀ k L (track k L) =
      nativePositionShellRowsT_withContacts labels D g p L (track k L) := by
    unfold nativePositionTorusTrackShell
    exact dite_eq_left hT
  change HasSum (fun l => read (row (k+1) L hT m (nativePositionTorusTrackShell base D g j₀ k L
    (track k L)) l)) _
  rw [hShell]
  fin_cases m
  · exact H.1 read hread
  · exact H.2 read hread

end TiltedIsing.Impl.Reference.Packet7R1
