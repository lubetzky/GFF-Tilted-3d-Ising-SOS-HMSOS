-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
public import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import all TiltedIsing.Impl.Reference.NativeSeedProbeMass
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalShellSmooth
import Mathlib.Tactic

/-! # Readout of the marked contact rows on the outgoing torus mask -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordered marked contact with black chirality `v` and white chirality `w`.
The order is the order used by the Taylor contact labels. -/
@[expose] def nativeMarkedContactColors (v w : ℤˣ) : Fin 2 → Bool × Bool :=
  if v = -1 ∧ w = 1 then ![(true, false), (false, true)]
  else ![(decide (v = 1), true), (decide (w = 1), false)]

private theorem mixed_phiIdx_ne {m : ℕ} (i k : Fin m) : phiIdx i false ≠ phiIdx k true := by
  simp [phiIdx_inj]

private theorem mixedPair_neutral (c L T : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (v w : ℤˣ) :
    ∀ z, (∏ k ∈ ({phiIdx (irEquiv c L (⟨n, hn⟩, v)) false,
      phiIdx (irEquiv c L (⟨n, hn⟩, w)) true} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z k) = 1 := by
  intro z
  rw [Finset.prod_insert (by simpa using mixed_phiIdx_ne _ _), Finset.prod_singleton,
    kineticTranslation_phiIdx, kineticTranslation_phiIdx, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  simp only [Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, ite_true,
    referenceDensityTorusRawFourierPhase, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- The coefficient of the ordered black and white pair at a common retained mode.
The sign makes the probe agree with the ordering of the contact label. -/
@[expose] noncomputable def nativeMarkedContactModeRead (c L : ℝ) (n : ℤ × ℤ)
    (hn : n ∈ irModes c L) (v w : ℤˣ) : Alg (irDim c L) →ₗ[ℂ] ℂ :=
  let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) false
  let k := phiIdx (irEquiv c L (⟨n, hn⟩, w)) true
  ((if v = -1 ∧ w = 1 then (L : ℂ)^2 else -(L : ℂ)^2) *
    (if i < k then 1 else -1)) • (basis _).coord {i, k}

/-- The mode read is unchanged by the receiving mask whenever the mode lies in it. -/
theorem nativeMarkedContactModeRead_lowModeProjection
    (c L : ℝ) (j : ℕ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (v w : ℤˣ)
    (hmesh : planeNorm (adaptedMode L n) ≤ c / 2^j) (Y : Alg (irDim c L)) :
    nativeMarkedContactModeRead c L n hn v w (nativeReceivingLowModeProjection c L j Y) =
      nativeMarkedContactModeRead c L n hn v w Y := by
  let i := irEquiv c L (⟨n, hn⟩, v)
  let k := irEquiv c L (⟨n, hn⟩, w)
  have hi : i ∈ lowShellModes c L j := by simpa [i, lowShellModes] using hmesh
  have hk : k ∈ lowShellModes c L j := by simpa [k, lowShellModes] using hmesh
  simp only [nativeMarkedContactModeRead, LinearMap.smul_apply, smul_eq_mul,
    nativeReceivingLowModeProjection_eq, Module.Basis.coord_apply, repr_torus]
  rw [Finset.prod_eq_one, one_mul]
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · rw [blockMode_phi, ite_eq_left hi]
  · rw [Finset.mem_singleton.mp hl]
    rw [blockMode_phi, ite_eq_left hk]

private theorem occurrenceJet_nil_zero_apply (c L T : ℝ) (a : ℂ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ) (b : Bool) (β : Bool × Bool) :
    nativeOrdinaryOccurrenceJet c L T a β [] 0 (phiIdx (irEquiv c L (⟨n, hn⟩, w)) b) =
      if decide (w = 1) = β.1 ∧ b = !β.2 then
        ((T : ℂ)^2)⁻¹ * (if β.2 then -a⁻¹ else a⁻¹) else 0 := by
  classical
  let J : IRPair c L := (⟨n, hn⟩, w)
  unfold nativeOrdinaryOccurrenceJet
  rw [Finset.sum_apply, Finset.sum_eq_single J]
  · simp only [Pi.smul_apply, smul_eq_mul, List.map_nil, List.prod_nil, mul_one, J]
    cases β with
    | mk col sign =>
      cases sign <;> cases b <;>
        simp [referenceDensityTorusRawFourierPhase, phiIdx_inj]
      split_ifs <;> simp
  · intro k _ hk
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne, mul_zero, mul_zero]
    intro h
    exact hk ((irEquiv c L).injective (phiIdx_inj.mp h).1.symm)
  · exact fun h => (h (Finset.mem_univ J)).elim

/-- A marked contact atom has the same normalized read at every retained mode. -/
theorem nativeMarkedContactModeRead_atom (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) (v w : ℤˣ) (α : ℂ) :
    nativeMarkedContactModeRead c L n hn v w
      (nativeSuccessorPairedJetWord c L T a (nativeMarkedContactColors v w) (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α)) =
      α * (a⁻¹^2 * ((L : ℂ)/T)^2) := by
  classical
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
  simp only [nativeMarkedContactModeRead, LinearMap.smul_apply, smul_eq_mul]
  rw [nativePositionContactAtom_coord c L T a _ (mixedPair_neutral c L T n hn v w)]
  unfold nativeOrdinaryLabelledRetainedRead
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) false
  let k := phiIdx (irEquiv c L (⟨n, hn⟩, w)) true
  let u := nativeOrdinaryOccurrenceJet c L T a (nativeMarkedContactColors v w 0) [] 0
  let z := nativeOrdinaryOccurrenceJet c L T a (nativeMarkedContactColors v w 1) [] 0
  change ((_ * (if i < k then 1 else -1)) * ((T : ℂ)^2 *
    ((basis _).coord {i,k} (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ z) * α))) = _
  have hCoord {b d : Fin (4 * irDim c L)} (h : b < d) :
      (basis (irDim c L)).coord {b,d} (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ z) =
        u b * z d - u d * z b :=
    exteriorCoord_pair' (d := 2 * irDim c L) (by omega) h u z
  have hOr : (if i < k then (1 : ℂ) else -1) *
      (basis _).coord {i,k} (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ z) =
      u i * z k - u k * z i := by
    rcases lt_or_gt_of_ne (mixed_phiIdx_ne (irEquiv c L (⟨n, hn⟩, v))
      (irEquiv c L (⟨n, hn⟩, w))) with h | h
    · rw [ite_eq_left h, hCoord h, one_mul]
    · rw [ite_eq_right h.not_gt, Finset.pair_comm, hCoord h]
      ring
  rw [show ∀ (b d e f g : ℂ), (b*d)*(e*(f*g)) = b*e*(d*f)*g by
      intros
      ring, hOr]
  simp only [u, z, i, k, occurrenceJet_nil_zero_apply]
  rcases Int.units_eq_one_or v with rfl | rfl <;> rcases Int.units_eq_one_or w with rfl | rfl <;>
    norm_num [nativeMarkedContactColors, show (-1 : ℤˣ) ≠ 1 by decide] <;>
    field_simp

/-- Read the marked contact on a finite average of outgoing modes. Each mode must lie in
the receiving mask. The same average of the other rows gives the exact signed correction. -/
theorem nativeMarkedContactAmplitude_of_transferReads
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (a : ℂ) (v w : ℤˣ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
    let β : NativePositionLocalLabel 1 := nativeMarkedContactColors v w
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 β
    let Q := nativeReceivingLowModeProjection c L (j+1)
    ∀ (x : Alg (irDim c L)) (modes : Finset {n // n ∈ irModes c L}), modes.Nonempty →
    (∀ n ∈ modes, planeNorm (adaptedMode L n.val) ≤ c / 2^(j+1)) →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Y, read (Q Y) = read Y) →
      HasSum (fun l => read (word l)) (read (Q (nativeReceivingTransfer D g L j x)))) →
    let read := ((modes.card : ℂ)⁻¹) •
      ∑ n ∈ modes, nativeMarkedContactModeRead c L n.val n.property v w
    HasSum (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      l ≠ .contact β} => read (word l.val))
      (read (nativeReceivingTransfer D g L j x) - α * (a⁻¹^2 * ((L : ℂ)/T)^2)) := by
  classical
  intro c T new rows word β α Q x modes hne hmesh hrep read
  have hmask (Y : Alg (irDim c L)) : read (Q Y) = read Y := by
    simp only [read, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun n hn =>
      nativeMarkedContactModeRead_lowModeProjection c L (j+1) n.val n.property v w (hmesh n hn) Y
  have hatom : word (.contact β) = nativeSuccessorPairedJetWord c L T a
      (nativeMarkedContactColors v w) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α) := by
    change nativeSuccessorPairedJetWord c L T a (nativeMarkedContactColors v w) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
        (α - nativePositionKineticContacts D g (j+1) 1 β)) = _
    rw [show nativePositionKineticContacts D g (j+1) 1 β = 0 from rfl, sub_zero]
  have hread : read (word (.contact β)) = α * (a⁻¹^2 * ((L : ℂ)/T)^2) := by
    simp only [hatom, read, LinearMap.smul_apply, LinearMap.sum_apply,
      nativeMarkedContactModeRead_atom, smul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    have hcard : (modes.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  have h := hasSum_subtype_ne (hrep read hmask) (.contact β)
  simpa only [hmask, hread] using h

/-- On a diagonal pair the oriented coefficient is the native two-point kernel. -/
theorem nativeMarkedContactModeRead_diagonal (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (w : ℤˣ) (Y : Alg (irDim c L)) :
    nativeMarkedContactModeRead c L n hn w w Y = twoPointKernel c L Y n w := by
  have hw : ¬ (w = -1 ∧ w = 1) := by
    rintro ⟨h, h'⟩
    exact (show (-1 : ℤˣ) ≠ 1 by decide) (h.symm.trans h')
  simp only [nativeMarkedContactModeRead, ite_eq_right hw, ite_eq_left (phiIdx_false_lt_true _),
    mul_one, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, twoPointKernel,
    dite_eq_left hn, pairCoeff, neg_mul, mul_neg]

/-- A charge-invariant transfer has zero mixed contact read at each retained mode. -/
theorem nativeMarkedContactModeRead_mixed_eq_zero_of_charge
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) {v w : ℤˣ} (hv : v ≠ w)
    (Y : Alg (irDim c L)) (hY : nativeChargeMap c L Y = Y) :
    nativeMarkedContactModeRead c L n hn v w Y = 0 := by
  simp only [nativeMarkedContactModeRead, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply,
    repr_mixedPair_eq_zero_of_nativeChargeMap_eq hY (⟨n, hn⟩, v) (⟨n, hn⟩, w) hv, mul_zero]

/-- Any fixed finite set of readout modes, including the four modes of the local
diagonal value, is eventually retained and lies in the outgoing mask at fixed depth. -/
theorem eventually_nativeMarkedContactModes_in_lowShell (D : AdaptedInfraredCutoffData)
    (j : ℕ) (modes : Finset (ℤ × ℤ)) :
    ∀ᶠ L : ℝ in atTop, ∀ n ∈ modes,
      n ∈ irModes (packet7InitialRadius D) L ∧
        planeNorm (adaptedMode L n) ≤ packet7InitialRadius D / 2^j := by
  let c := packet7InitialRadius D
  have hc : 0 < c := packet7InitialRadius_pos D
  have hR : 0 < c / (2 : ℝ)^j := by positivity
  rw [eventually_all_finset]
  intro n _
  have hlim : Tendsto (fun L => planeNorm (adaptedMode L n)) atTop (𝓝 0) := by
    have h := continuous_planeNorm.continuousAt.tendsto.comp (tendsto_adaptedMode n)
    change Tendsto (fun L => planeNorm (adaptedMode L n)) atTop (𝓝 (planeNorm 0)) at h
    simpa only [show planeNorm 0 = 0 by simp [planeNorm]] using h
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hc),
    hlim.eventually (ge_mem_nhds hR)] with L hL htop hmask
  exact ⟨by
    by_contra hn
    exact (not_le_of_gt htop) (le_planeNorm_of_not_mem_irModes hc hL hn), hmask⟩

end TiltedIsing.Impl.Reference.Packet7R1
