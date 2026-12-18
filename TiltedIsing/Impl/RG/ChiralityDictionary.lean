-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # The flavor/chirality dictionary for the density coefficients `c_{r,ω}`

 The density coefficients of the selected record
`Packet8NativeSelectedDensityAt` are `c: Fin 3 → Fin 2 → ℂ`, indexed by the lattice flavor
`f: Fin 2` (the flavor of the source's `L_f`, eq. (5.31) [`eq:marked-source-convolution`]), while the plane transport
`packet9TransportedSource` and `referenceLatticeAnnularSource` take a Boolean chirality
`ω : Bool` (`true` is GMT20's `+`, `referenceLatticeGMT20Dispersion A true`).

The dictionary is read off, not stipulated.

* `referenceLatticeFlavorChirality f = decide (f = 0)`
 (`ReferenceLatticeAdaptedData.lean`): the source's flavor `0` is GMT20's `+` flavor, built
 from the ADAPTED matrix of the datum `D`, and flavor `1` is the `-` flavor.
* The reference run uses the ORIENTED datum (`referenceLatticeOriented D`, with
 `det A > 0`, Lemma 5.32 [`lem:marked-source-comparison`]): the lattice flavor `f` of `D` is the flavor
 `referenceLatticeOrientedFlavor D f` of the oriented datum
 (`ReferenceLatticeFlavorExchange.lean`), the identity if `det A > 0` and the transposition
 otherwise. The packaged native run carries this relabelling: the raw density of the history at
 the lattice flavor `ω` is the native density of the chirality
 `packet7C3Chirality (referenceLatticeOrientedFlavor G ω)`, where `packet7C3Chirality f = 1`
 iff `f = 0` (`Reference/C3NativeRun.lean`, `packet7C3ReferenceDensityHistory`).

Consequently the plane chirality carried by the lattice flavor `f` is
`referenceLatticeFlavorChirality (referenceLatticeOrientedFlavor D f)`, which is `true` exactly
when the ORIENTED flavor of `f` is `0`. In particular the naive reading `ω = true ↔ f = 1` is
wrong, and `ω = true ↔ f = 0` holds only if `det A > 0`
(`packet9FlavorChirality_of_det_pos`, `packet9FlavorChirality_of_det_not_pos`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The plane chirality (`true` is `+`) of the lattice flavor `f` of `D`: the GMT20 chirality of
the flavor of the oriented datum into which `f` is relabelled (eq. (5.31) [`eq:marked-source-convolution`];
`referenceLatticeFlavorChirality`, `referenceLatticeOrientedFlavor`). -/
noncomputable def packet9FlavorChirality (D : AdaptedInfraredCutoffData) (f : Fin 2) : Bool :=
  referenceLatticeFlavorChirality (referenceLatticeOrientedFlavor D f)

/-- The plane chirality is `true` exactly when the oriented flavor is `0`. -/
theorem packet9FlavorChirality_eq_true_iff (D : AdaptedInfraredCutoffData) (f : Fin 2) :
    packet9FlavorChirality D f = true ↔ referenceLatticeOrientedFlavor D f = 0 := by
  simp [packet9FlavorChirality, referenceLatticeFlavorChirality]

/-- If `det A > 0` the orientation is trivial and flavor `0` is chirality `true`. -/
theorem packet9FlavorChirality_of_det_pos (D : AdaptedInfraredCutoffData)
    (h : 0 < (referenceLatticeAdaptedMatrix D).det) (f : Fin 2) :
    packet9FlavorChirality D f = decide (f = 0) := by
  simp [packet9FlavorChirality, referenceLatticeOrientedFlavor, h,
    referenceLatticeFlavorChirality]

/-- If `det A ≤ 0` the orientation is the exchange of the two flavors, and flavor `1` is
chirality `true`. -/
theorem packet9FlavorChirality_of_det_not_pos (D : AdaptedInfraredCutoffData)
    (h : ¬ 0 < (referenceLatticeAdaptedMatrix D).det) (f : Fin 2) :
    packet9FlavorChirality D f = decide (f = 1) := by
  fin_cases f <;>
    simp [packet9FlavorChirality, referenceLatticeOrientedFlavor, h,
      referenceLatticeFlavorChirality]

/-- The flavor/chirality dictionary is a bijection `Fin 2 ≃ Bool`: both the orientation and the
flavor-to-chirality map are bijections. -/
theorem packet9FlavorChirality_bijective (D : AdaptedInfraredCutoffData) :
    Function.Bijective (packet9FlavorChirality D) := by
  constructor
  · intro f g hfg
    have hinj : ∀ a b : Fin 2,
        referenceLatticeFlavorChirality a = referenceLatticeFlavorChirality b → a = b := by decide
    have h : referenceLatticeOrientedFlavor D f = referenceLatticeOrientedFlavor D g :=
      hinj _ _ hfg
    have := congrArg (referenceLatticeOrientedFlavor D) h
    rwa [referenceLatticeOrientedFlavor_involutive, referenceLatticeOrientedFlavor_involutive]
      at this
  · intro ω
    refine ⟨referenceLatticeOrientedFlavor D (if ω then 0 else 1), ?_⟩
    rw [packet9FlavorChirality, referenceLatticeOrientedFlavor_involutive]
    cases ω <;> simp [referenceLatticeFlavorChirality]

/-- The dictionary as an equivalence. -/
noncomputable def packet9FlavorChiralityEquiv (D : AdaptedInfraredCutoffData) : Fin 2 ≃ Bool :=
  Equiv.ofBijective _ (packet9FlavorChirality_bijective D)

@[simp] theorem packet9FlavorChiralityEquiv_apply (D : AdaptedInfraredCutoffData) (f : Fin 2) :
    packet9FlavorChiralityEquiv D f = packet9FlavorChirality D f := rfl

/-- The lattice flavor carried by the plane chirality `ω`: the oriented flavor `0` for `true`
and `1` for `false`, relabelled back (the relabelling is an involution). -/
theorem packet9FlavorChiralityEquiv_symm (D : AdaptedInfraredCutoffData) (ω : Bool) :
    (packet9FlavorChiralityEquiv D).symm ω =
      referenceLatticeOrientedFlavor D (if ω then 0 else 1) := by
  rw [Equiv.symm_apply_eq, packet9FlavorChiralityEquiv_apply, packet9FlavorChirality,
    referenceLatticeOrientedFlavor_involutive]
  cases ω <;> simp [referenceLatticeFlavorChirality]

/-- The density coefficients `c_{r,f}` of the selected record, indexed by the lattice flavor,
transported to the plane chirality by the dictionary: `c'_{r,ω} = c_{r,f}` for the flavor `f`
with `packet9FlavorChirality D f = ω`. -/
noncomputable def packet9ChiralityTransport (D : AdaptedInfraredCutoffData)
    (c : Fin 3 → Fin 2 → ℂ) : Fin 3 → Bool → ℂ :=
  fun r ω => c r ((packet9FlavorChiralityEquiv D).symm ω)

/-- The transport reads every coefficient back at its own flavor. -/
theorem packet9ChiralityTransport_apply (D : AdaptedInfraredCutoffData) (c : Fin 3 → Fin 2 → ℂ)
    (r : Fin 3) (f : Fin 2) :
    packet9ChiralityTransport D c r (packet9FlavorChirality D f) = c r f := by
  change c r ((packet9FlavorChiralityEquiv D).symm (packet9FlavorChiralityEquiv D f)) = _
  rw [Equiv.symm_apply_apply]

/-- If `det A > 0`, the coefficient at chirality `true` is the flavor-`0` coefficient and at
`false` the flavor-`1` coefficient. -/
theorem packet9ChiralityTransport_of_det_pos (D : AdaptedInfraredCutoffData)
    (h : 0 < (referenceLatticeAdaptedMatrix D).det) (c : Fin 3 → Fin 2 → ℂ) (r : Fin 3) :
    packet9ChiralityTransport D c r true = c r 0 ∧
      packet9ChiralityTransport D c r false = c r 1 := by
  constructor
  · have := packet9ChiralityTransport_apply D c r 0
    rwa [packet9FlavorChirality_of_det_pos D h] at this
  · have := packet9ChiralityTransport_apply D c r 1
    rwa [packet9FlavorChirality_of_det_pos D h] at this

/-- If `det A ≤ 0`, the coefficient at chirality `true` is the flavor-`1` coefficient and at
`false` the flavor-`0` coefficient. -/
theorem packet9ChiralityTransport_of_det_not_pos (D : AdaptedInfraredCutoffData)
    (h : ¬ 0 < (referenceLatticeAdaptedMatrix D).det) (c : Fin 3 → Fin 2 → ℂ) (r : Fin 3) :
    packet9ChiralityTransport D c r true = c r 1 ∧
      packet9ChiralityTransport D c r false = c r 0 := by
  constructor
  · have := packet9ChiralityTransport_apply D c r 1
    rwa [packet9FlavorChirality_of_det_not_pos D h] at this
  · have := packet9ChiralityTransport_apply D c r 0
    rwa [packet9FlavorChirality_of_det_not_pos D h] at this

end TiltedIsing.Impl.RG
