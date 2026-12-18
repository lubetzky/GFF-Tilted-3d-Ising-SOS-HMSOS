-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactRowsSummable
public import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import Mathlib.Tactic

/-! # The masked readout of one sector of the torus shell rows

On the selected torus, on the activity range of the incoming sector
masses and for outgoing rows of finite mass, the masked receiving read
of all rows of one sector of the native shell with its signed contacts
and kinetic subtraction is the absolutely convergent sum, over tuple
orders and tuples, of the field-divided native cumulants of the incoming
words, minus the kinetic atoms. The carried and contracted contacts
removed by the Taylor trims are restored by the contact rows and cancel. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The local contact words carry at most one derivative per field. -/
theorem nativePositionLocalWordLabels_directions_length_le_two (m : Fin 2)
    (l : NativePositionLocalLabel m) (k : Fin (nativePositionLocalWordLabels.degree m l)) :
    (nativePositionLocalWordLabels.directions m l k).length ≤ 2 := by
  induction m using Fin.cases with
  | zero =>
    rcases l with ⟨β, _ | ⟨field, axis⟩⟩ | β
    · simp [nativePositionLocalWordLabels, nativePositionQuadraticContactDirs]
    · change (nativePositionQuadraticContactDirs (some (field, axis)) k).length ≤ 2
      simp only [nativePositionQuadraticContactDirs]
      split_ifs <;> simp
    · change ([] : List (Fin 2)).length ≤ 2
      simp
  | succ n =>
    change ([] : List (Fin 2)).length ≤ 2
    simp

/-- A row of finite labelled mass has finite variation. -/
theorem isFiniteMeasure_variation_of_nativeJetMass_lt_top {f m : ℕ}
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hf : 0 < f)
    (dirs : Fin f → List (Fin 2)) (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (h : nativeJetMass T κ ρ s r dirs V < ⊤) : IsFiniteMeasure V.variation := by
  have : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
  have hc : ENNReal.ofReal (ρ^f * (Real.sqrt s)^f * s^(ordinaryJetOrder dirs + m) / s^2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := Real.sqrt_pos.mpr hs
    positivity
  have hI : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂V.variation) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right h.ne hc
  constructor
  rw [← lintegral_one]
  exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (r*T) κ hκ _).trans_lt hI

/-- The field-divided native cumulant read of one incoming tuple, with
the ordinary reciprocal vertex count, the incoming marked conversion
and the factorial of the tuple order. -/
@[expose] noncomputable def nativePositionTupleCumulantRead
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels) (m : Fin 2) {r : ℕ} (p : NativePositionShellTuple I m r)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) : ℂ :=
  let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
  let scale (k : Fin (r+1)) : ℂ :=
    if nativePositionTupleSector m k = 0 then 1 else (nativeDivisor D g j)⁻¹
  let input (k : Fin (r+1)) := nativeSuccessorPairedJetWord (packet7InitialRadius D) L
    (packet7InitialRadius D / 2 * L)
    (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    (labels.colors _ (p k)) (labels.directions _ (p k)) (U _ (p k))
  (factor * ∏ k, scale k ^ (labels.degree _ (p k) / 2)) *
    ((r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun k => splitAlg (substitute (input k))))))

/-- At order zero the cumulant read is the incoming conversion times the
one-vertex cumulant read. -/
theorem nativePositionTupleCumulantRead_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels) (m : Fin 2) (p : NativePositionShellTuple I m 0)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    nativePositionTupleCumulantRead labels D g j L U m p read =
      (if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) ^ (labels.degree m (p 0) / 2) *
        read (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal (nativeReceivingCovariance D g L j))
          (fun k => splitAlg (substitute (nativeSuccessorPairedJetWord (packet7InitialRadius D) L
            (packet7InitialRadius D / 2 * L)
            (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
            (labels.colors _ (p k)) (labels.directions _ (p k)) (U _ (p k))))))) := by
  have hSector : nativePositionTupleSector m (0 : Fin (0+1)) = m := rfl
  have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by split_ifs <;> simp
  simp only [nativePositionTupleCumulantRead, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
    hFactor, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one]
  rfl

/-- The algebra of one sector: the carried plus unary rows and the
higher-order rows read out to the cumulants minus their contacts, and
the contact rows restore those contacts. -/
theorem sector_tsum_eq_of_rowIdentities {J : Type*} {Tup : ℕ → Type*} (e : J ≃ Tup 0)
    (Car : J → ℂ) (Wk cum wC : ∀ r, Tup r → ℂ) (cC : J → ℂ) (K kin : ℂ)
    (hCar : Summable Car) (hWk : ∀ r, Summable (Wk r)) (hWkR : Summable fun r => ∑' p, Wk r p)
    (hcC : Summable cC) (hwC : ∀ r, Summable (wC r)) (hwCR : Summable fun r => ∑' p, wC r p)
    (h0 : ∀ p, Car (e.symm p) + Wk 0 p = cum 0 p - cC (e.symm p) - wC 0 p)
    (hPos : ∀ r p, Wk (r+1) p = cum (r+1) p - wC (r+1) p)
    (hK : K = (∑' i, cC i) + (∑' r, ∑' p, wC r p) - kin) :
    (∀ r, Summable (cum r)) ∧ (Summable fun r => ∑' p, cum r p) ∧
      (∑' i, Car i) + (∑' r, ∑' p, Wk r p) + K = (∑' r, ∑' p, cum r p) - kin := by
  have hCarE : Summable fun p => Car (e.symm p) := e.symm.summable_iff.mpr hCar
  have hcCE : Summable fun p => cC (e.symm p) := e.symm.summable_iff.mpr hcC
  have hCum0Eq : cum 0 = fun p => Car (e.symm p) + Wk 0 p + cC (e.symm p) + wC 0 p := by
    funext p
    rw [h0 p]
    ring
  have hCumEq (r : ℕ) : cum (r+1) = fun p => Wk (r+1) p + wC (r+1) p := by
    funext p
    rw [hPos r p]
    ring
  have hCum0 : Summable (cum 0) := by
    rw [hCum0Eq]
    exact ((hCarE.add (hWk 0)).add hcCE).add (hwC 0)
  have hCumS (r : ℕ) : Summable (cum (r+1)) := by
    rw [hCumEq r]
    exact (hWk (r+1)).add (hwC (r+1))
  have hCum : ∀ r, Summable (cum r) := by
    intro r
    cases r with
    | zero => exact hCum0
    | succ r => exact hCumS r
  have hTail (r : ℕ) : (∑' p, cum (r+1) p) = (∑' p, Wk (r+1) p) + ∑' p, wC (r+1) p := by
    rw [hCumEq r]
    exact (hWk (r+1)).tsum_add (hwC (r+1))
  have hWkT : Summable fun r => ∑' p, Wk (r+1) p := (summable_nat_add_iff 1).mpr hWkR
  have hwCT : Summable fun r => ∑' p, wC (r+1) p := (summable_nat_add_iff 1).mpr hwCR
  have hCumT : Summable fun r => ∑' p, cum (r+1) p := by
    simp_rw [hTail]
    exact hWkT.add hwCT
  have hCumR : Summable fun r => ∑' p, cum r p := (summable_nat_add_iff 1).mp hCumT
  refine ⟨hCum, hCumR, ?_⟩
  have hZero : (∑' p, cum 0 p) =
      (∑' i, Car i) + (∑' p, Wk 0 p) + (∑' i, cC i) + ∑' p, wC 0 p := by
    rw [hCum0Eq, (((hCarE.add (hWk 0)).add hcCE)).tsum_add (hwC 0),
      ((hCarE.add (hWk 0))).tsum_add hcCE, hCarE.tsum_add (hWk 0),
      e.symm.tsum_eq Car, e.symm.tsum_eq cC]
  rw [hCumR.tsum_eq_zero_add, hWkR.tsum_eq_zero_add, hK, hZero, hwCR.tsum_eq_zero_add]
  simp_rw [hTail]
  rw [hWkT.tsum_add hwCT]
  ring

private abbrev SectorCarryLabel {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (m : Fin 2) := Σ i : I m, (nativePositionCarryTrim labels i).Branch

private abbrev SectorWickLabel {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (m : Fin 2) := Σ r, Σ p : NativePositionShellTuple I m r, NativePositionWickBranch labels m p

private def sectorShellLabelEquiv {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (m : Fin 2) :
    SectorCarryLabel labels m ⊕ (SectorWickLabel labels m ⊕ C m) ≃
      NativePositionShellLabel labels (C := C) m where
  toFun
    | .inl ⟨i,b⟩ => .carry i b
    | .inr (.inl ⟨r,p,K,b⟩) => .wick r p K.val K.property b
    | .inr (.inr i) => .contact i
  invFun
    | .carry i b => .inl ⟨i,b⟩
    | .wick r p K h b => .inr (.inl ⟨r,p,⟨K,h⟩,b⟩)
    | .contact i => .inr (.inr i)
  left_inv := by
    rintro (⟨i,b⟩ | ⟨r,p,⟨K,h⟩,b⟩ | i) <;> rfl
  right_inv := by intro l; cases l <;> rfl

/-- **Sector identity of the torus shell rows.** On the selected torus,
at fixed depth, on the activity range of the incoming sector masses and
for outgoing rows of finite mass, the masked receiving reads of all rows
of one sector of the native shell with signed contacts and kinetic
subtraction are absolutely summable. Their sum is the sum over tuple
orders and tuples of the outgoing field division times the
field-divided native cumulant read, minus the kinetic atoms. -/
theorem selectedPositionTorusShellRows_maskedRead_hasSum.{u}
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type u} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a₀ A : ℝ), 0 < a₀ → 0 < A → a₀ + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let T := c/2*L
      let spatial (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass T κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ (m : Fin 2) (ρ : ℝ), 0 < ρ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L U
      nativeJetFamilyMass (new.degree m) T κ ρ (R/2) (R/2) (new.directions m) (rows m) < ⊤ →
      ∀ u : Finset (Fin (4*irDim c L)),
      let Q := nativeReceivingLowModeProjection c L j
      let read := (basis _).coord u
      let ζ : ℂ := if m = 0 then nativeDivisor D g (j+1) else 1
      let kinetic := ∑ l : NativePositionLocalLabel m,
        (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read
          (nativePositionLocalWordLabels.colors m l)
          (fun k => (nativePositionLocalWordLabels.directions m l k).map ![(1,0),(0,1)]) 0 *
          nativePositionKineticContacts D g (j+1) m l
      read 1 = 0 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, read (Q Z) = read Z) →
      (Summable fun r => ∑' p : NativePositionShellTuple I m r,
          ζ⁻¹ ^ (u.card / 2) * nativePositionTupleCumulantRead labels D g j L U m p read) ∧
      HasSum (fun l => read (Q (nativeSuccessorPairedJetWord c L T a (new.colors m l)
          (new.directions m l) (rows m l))))
        ((∑' r, ∑' p : NativePositionShellTuple I m r,
          ζ⁻¹ ^ (u.card / 2) * nativePositionTupleCumulantRead labels D g j L U m p read) -
          kinetic) := by
  classical
  obtain ⟨θ, Γ, κa, hθ, hΓ, hκa, hAtom⟩ := selectedPositionTorusShellTaylorContacts_atomRead.{u} P
  obtain ⟨κu, hκu, hUn⟩ := selectedPositionTorusUnaryCarry_maskedCoord_eq_cumulant.{u, 0} P
  obtain ⟨κw, hκw, hWk⟩ := selectedPositionTorusWickTuple_maskedCoord_eq_cumulant.{u, 0} P
  refine ⟨θ, Γ, min κa (min κu κw), hθ, hΓ, lt_min hκa (lt_min hκu hκw), ?_⟩
  intro chart g j D c R a hz L hL _ _ _ κ hκ hcap I labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    T spatial hU d price hE hSmall m ρ hρ new rows hOut u Q read ζ kinetic hRead1 hNeutral hMask
  have hR : 0 < R := by dsimp [R]; positivity
  have hκa' : κ ≤ κa := hcap.trans (min_le_left _ _)
  have hκu' : κ ≤ κu := (hcap.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hκw' : κ ≤ κw := (hcap.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hFinite (n : Fin 2) (i : I n) : IsFiniteMeasure (U n i).variation := by
    let _ : Nonempty (Fin (labels.degree n i) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n i⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le _).trans_lt
      (hU n i)
  have hu : u.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply one_ne_zero (α := ℂ)
    rw [← hRead1]
    change (1 : ℂ) = (basis _).coord ∅ 1
    rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  -- the contact rows
  let TC (n : Fin 2) (l : NativePositionLocalLabel n) :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U n l
  let localRows := nativePositionContactAtoms nativePositionLocalWordLabels
    (fun n l => TC n l - nativePositionKineticContacts D g (j+1) n l)
  obtain ⟨hAtomEq, hcC, hwC, hwCR⟩ := hAtom chart g j hz hL κ hκ hκa' labels U a₀ A ha₀ hA hRes
    hGram hRes' hDirs hU hE hSmall c a u hNeutral m
  -- absolute summability of the masked reads
  obtain ⟨F, hFdef⟩ : ∃ F : NativePositionShellLabel labels (C := NativePositionLocalLabel) m → ℂ,
      F = fun l => read (Q (nativeSuccessorPairedJetWord c L T a (new.colors m l)
        (new.directions m l) (rows m l))) := ⟨_, rfl⟩
  have hRowsFinite (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) m) :
      IsFiniteMeasure (rows m l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR)
      (new.positive m l) (new.directions m l) (rows m l)
      ((ENNReal.le_tsum l).trans_lt hOut)
  have hFS : Summable F := by
    have hDirsNew := nativePositionShellWordLabels_directions_length_le_two labels
      nativePositionLocalWordLabels hDirs nativePositionLocalWordLabels_directions_length_le_two m
    have H := summable_norm_nativeSuccessorPairedJetCoord_of_mass (new.degree m) c L T κ ρ
      (R/2) (R/2) hκ.le hρ (half_pos hR) a u hu (new.colors m) (new.directions m) hDirsNew
      (rows m) hOut
    refine H.of_norm.congr fun l => ?_
    rw [hFdef]
    change _ = read (Q _)
    rw [hMask]
    exact (coord_nativeSuccessorPairedJetWord c L T a _ _ _ u).symm
  -- decomposition by label kind
  let e' := sectorShellLabelEquiv labels (C := NativePositionLocalLabel) m
  have hG : Summable (F ∘ e') := e'.summable_iff.mpr hFS
  have hGl : Summable ((F ∘ e') ∘ Sum.inl) := hG.comp_injective Sum.inl_injective
  have hGr : Summable ((F ∘ e') ∘ Sum.inr) := hG.comp_injective Sum.inr_injective
  have hGrl : Summable (((F ∘ e') ∘ Sum.inr) ∘ Sum.inl) := hGr.comp_injective Sum.inl_injective
  have hGrr : Summable (((F ∘ e') ∘ Sum.inr) ∘ Sum.inr) := hGr.comp_injective Sum.inr_injective
  have hSplit : (∑' l, F l) = (∑' x, F (e' (.inl x))) +
      ((∑' x, F (e' (.inr (.inl x)))) + ∑' x, F (e' (.inr (.inr x)))) :=
    calc (∑' l, F l) = ∑' x, (F ∘ e') x := (e'.tsum_eq F).symm
      _ = (∑' x, (F ∘ e') (.inl x)) + ∑' x, (F ∘ e') (.inr x) := Summable.tsum_sum hGl hGr
      _ = _ := congrArg (fun z => (∑' x, (F ∘ e') (.inl x)) + z) (Summable.tsum_sum hGrl hGrr)
  let Car (i : I m) := ∑' b, F (.carry i b)
  let Wk (r : ℕ) (p : NativePositionShellTuple I m r) :=
    ∑' l : NativePositionWickBranch labels m p, F (.wick r p l.1.val l.1.property l.2)
  have hCar : Summable Car := hGl.sigma
  have hCarT : (∑' x, F (e' (.inl x))) = ∑' i, Car i := hGl.tsum_sigma
  have hWkP (r : ℕ) : Summable (Wk r) := (hGrl.sigma_factor r).sigma
  have hWkInner (r : ℕ) : (∑' y : Σ p : NativePositionShellTuple I m r,
      NativePositionWickBranch labels m p, F (.wick r y.1 y.2.1.val y.2.1.property y.2.2)) =
      ∑' p, Wk r p := (hGrl.sigma_factor r).tsum_sigma
  have hWkR : Summable fun r => ∑' p, Wk r p := by
    exact hGrl.sigma.congr fun r => hWkInner r
  have hWkT : (∑' x, F (e' (.inr (.inl x)))) = ∑' r, ∑' p, Wk r p := by
    exact hGrl.tsum_sigma.trans (tsum_congr hWkInner)
  -- contact rows
  have hContact : (∑' x, F (e' (.inr (.inr x)))) =
      ((∑' i, ζ⁻¹ ^ (labels.degree m i/2) *
          (nativePositionCarryTrim labels i).contactReadT c L T R
            (inv_pos.mpr (pow_pos zero_lt_two _)) a (labels.colors m i) read
            (d m ^ (labels.degree m i/2) • U m i)) +
        ∑' r, ∑' p : NativePositionShellTuple I m r,
          ∑ K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
              (fun i => labels.colors _ (p i)) // 0 < K.pairs},
            ζ⁻¹ ^ (K.val.degree/2) *
              (K.val.trim (fun i => labels.directions _ (p i))
                (nativePositionSourceDegree_le m)).contactReadT c L T R
                  (inv_pos.mpr (pow_pos zero_lt_two _)) a K.val.colors read
                  (K.val.coefficient (nativePositionShellGeometryT D g j L) 0
                    (fun i => labels.directions _ (p i)) nativePositionTupleSource
                    (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i))
                    (if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1))) - kinetic := by
    rw [tsum_fintype, ← hAtomEq]
    have hAtom (l : NativePositionLocalLabel m) (z : ℂ) :
        read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalWordLabels.colors m l)
          (nativePositionLocalWordLabels.directions m l)
          (VectorMeasure.dirac
            (0 : (Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) z)) =
          (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read
            (nativePositionLocalWordLabels.colors m l)
            (fun i => (nativePositionLocalWordLabels.directions m l i).map ![(1,0),(0,1)]) 0 * z :=
      nativePositionLocalAtom_coord c L T a u hNeutral m l z
    have hF (l : NativePositionLocalLabel m) : F (e' (.inr (.inr l))) =
        read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalWordLabels.colors m l)
          (nativePositionLocalWordLabels.directions m l)
          (VectorMeasure.dirac
            (0 : (Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ)
            (TC m l - nativePositionKineticContacts D g (j+1) m l))) := by
      rw [hFdef]
      change read (Q _) = _
      rw [hMask]
      rfl
    simp only [hF, hAtom, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => (hAtom l _).symm
  -- assemble with the row identities
  let e : I m ≃ NativePositionShellTuple I m 0 :=
    (Equiv.prodUnique (I m) (Fin 0 → I 0)).symm.trans (nativePositionRootedTupleEquiv m 0)
  let cum (r : ℕ) (p : NativePositionShellTuple I m r) :=
    ζ⁻¹ ^ (u.card / 2) * nativePositionTupleCumulantRead labels D g j L U m p read
  have hIdentity := sector_tsum_eq_of_rowIdentities (J := I m) (Tup := NativePositionShellTuple I m)
    e Car Wk cum _ _ _ kinetic hCar hWkP hWkR
    hcC hwC hwCR ?_ ?_ hContact
  · obtain ⟨_, hCumR, hEq⟩ := hIdentity
    refine ⟨hCumR, ?_⟩
    have hHas := hFS.hasSum
    rw [hSplit, hCarT, hWkT, ← add_assoc, hEq, hFdef] at hHas
    exact hHas
  · intro p
    have : ∀ k, IsFiniteMeasure (U _ (p k)).variation := fun k => hFinite _ (p k)
    have H := hUn chart g j hz hL κ hκ hκu' labels nativePositionLocalWordLabels
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U localRows m p u
      (fun k => hDirs _ (p k)) (fun k => hU _ (p k)) hRead1 hNeutral hMask
    change (∑' b, F (.carry (p 0) b)) + (∑' l : NativePositionWickBranch labels m p,
      F (.wick 0 p l.1.val l.1.property l.2)) = ζ⁻¹ ^ (u.card / 2) *
        nativePositionTupleCumulantRead labels D g j L U m p read - _ - _
    rw [nativePositionTupleCumulantRead_zero, ← mul_assoc, tsum_fintype, tsum_fintype, hFdef]
    exact H
  · intro r p
    have : ∀ k, IsFiniteMeasure (U _ (p k)).variation := fun k => hFinite _ (p k)
    have H := hWk chart g j hz hL κ hκ hκw' labels nativePositionLocalWordLabels
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U localRows m (Nat.succ_pos r) p u
      (fun k => hDirs _ (p k)) (fun k => hU _ (p k)) hRead1 hNeutral hMask
    change (∑' l : NativePositionWickBranch labels m p,
      F (.wick (r+1) p l.1.val l.1.property l.2)) = ζ⁻¹ ^ (u.card / 2) *
        nativePositionTupleCumulantRead labels D g j L U m p read - _
    rw [tsum_fintype, hFdef]
    refine H.trans ?_
    congr 1
    exact mul_assoc _ _ _

end TiltedIsing.Impl.Reference.Packet7R1
