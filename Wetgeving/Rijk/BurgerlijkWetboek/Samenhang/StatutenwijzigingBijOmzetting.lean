import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVermogen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVermogen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Stichting
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsvergadering

/-!
# Samenhang: het besluit tot omzetting en de regels voor statutenwijziging (art. 2:18 BW)

Een besluit tot omzetting wordt genomen "met inachtneming van de vereisten voor een besluit tot statutenwijziging" (art. 2:18 lid 2
onder a). Die staan per rechtsvorm op een andere plaats. De negen tienden van art. 2:18 komen daar bovenop.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe het besluit tot omzetting is genomen, naar de regels die voor de oude rechtsvorm bij statutenwijziging gelden. -/
@[artikel "2:18" 2]
inductive OmzettingsbesluitVorm where
  /-- Vereniging, en via art. 2:53a ook coöperatie en onderlinge. `voorbereid`: `art2_42_voorbereiding`; `statutaireEis`: een andere
  meerderheid volgens de statuten, en of die is gehaald. -/
  | leden (voorbereid : Bool) (voor uitgebracht : Nat) (voltallig : Bool) (statutaireEis : Option Bool) (bepaling : TeWijzigenBepaling)
  /-- Nv of bv (art. 2:121 en 2:231 lid 1–3), met het voorstel van art. 2:123 of 2:233. `allenStemmenIn` en `adviesMogelijk` tellen alleen bij
  een bv (art. 2:224 lid 2). De goedkeuring van art. 2:231 lid 4 is bij een omzetting niet nodig (art. 2:181 lid 5). -/
  | aandeelhouders (wijziging : Statutenwijziging) (voorstel : Wijzigingsvoorstel) (allenStemmenIn adviesMogelijk : Bool)
  /-- Stichting (art. 2:293): haar statuten laten wijziging toe. -/
  | stichtingsorgaan (statutenLatenToe : Bool)

/-- Art. 2:18 lid 2 onder a: het besluit voldoet aan de regels voor statutenwijziging van deze rechtsvorm. De akte die art. 2:293 eist, is
die van art. 2:18 lid 2 onder c. -/
@[artikel "2:18" 2]
def OmzettingsbesluitVorm.voldoet (vorm : Rechtsvorm) (notarieleAkte : Bool) : OmzettingsbesluitVorm → Bool
  | .leden voorbereid voor uitgebracht voltallig eis bepaling =>
    [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].contains vorm && voorbereid &&
      art2_43_besluit voor uitgebracht voltallig eis bepaling
  | .aandeelhouders w voorstel allen advies => w.aangenomen &&
      ((vorm == .naamlozeVennootschap && art2_123_kanBesluiten voorstel w.stemming) ||
        (vorm == .beslotenVennootschap && art2_233_kanBesluiten voorstel allen advies))
  | .stichtingsorgaan toe => vorm == .stichting && (art2_293_wijziging toe notarieleAkte false false).1

/-- De stemmen op het besluit: (voor, uitgebracht). Een stichting heeft geen leden die stemmen. -/
def OmzettingsbesluitVorm.stemmen : OmzettingsbesluitVorm → Nat × Nat
  | .leden _ voor uitgebracht _ _ _ => (voor, uitgebracht)
  | .aandeelhouders w _ _ _ => (w.stemming.voor, w.stemming.uitgebracht)
  | .stichtingsorgaan _ => (0, 0)

/-- De omzetting met dit besluit: de vereisten voor statutenwijziging en de negen tienden rekenen met dezelfde stemming. -/
@[artikel "2:18" 2]
def OmzettingRechtspersoon.metBesluit (o : OmzettingRechtspersoon) (b : OmzettingsbesluitVorm) : OmzettingRechtspersoon :=
  { o with aanVereistenStatutenwijzigingVoldaan := b.voldoet o.oud o.notarieleAkteMetNieuweStatuten
           voorStemmen := b.stemmen.1, uitgebrachteStemmen := b.stemmen.2 }

/-- **Negen tienden van de stemmen is niet altijd genoeg.** Is de vergadering van een vereniging te laat opgeroepen, of sluiten de statuten
wijziging uit terwijl niet alle leden er zijn, dan blijft zij vereniging. Lag het voorstel van een nv niet ter inzage, dan helpt alleen een
eenstemmig besluit van een voltallige vergadering; bij een bv alleen de instemming van alle vergadergerechtigden na gelegenheid tot advies. Een nv die bv wordt, heeft geen negen tienden nodig maar wel de meerderheid
voor statutenwijziging, en een stichting kan zich alleen omzetten als haar statuten wijziging toelaten. -/
theorem art2_18_vereistenPerRechtsvorm :
    let o (oud nieuw : Rechtsvorm) : OmzettingRechtspersoon :=
      { oud, nieuw, besluitOmzetting := some {}, besluitStatutenwijziging := some {}, notarieleAkteMetNieuweStatuten := true,
        rechtspersoonVerzoektMetNotarieelOntwerp := true, machtigingVerleend := true, notarisVerklaartMachtiging := true }
    let opgeroepen (dagen : Nat) := art2_42_voorbereiding true false false false true true true dagen 5
    let vereniging (b : OmzettingsbesluitVorm) := ((o .vereniging .beslotenVennootschap).metBesluit b).vormNa
    let nv (s : Stemming) (inzage : Bool) := ((o .naamlozeVennootschap .beslotenVennootschap).metBesluit
      (.aandeelhouders { stemming := s } { tegelijkNeergelegd := inzage } true true)).vormNa
    let bv (voor : Nat) (inzage allen advies : Bool) := ((o .beslotenVennootschap .naamlozeVennootschap).metBesluit
      (.aandeelhouders { stemming := { voor, uitgebracht := 10 } } { tegelijkNeergelegd := inzage } allen advies)).vormNa
    let stichting (toe : Bool) := ((o .stichting .beslotenVennootschap).metBesluit (.stichtingsorgaan toe)).vormNa
    vereniging (.leden (opgeroepen 7) 9 10 false none .gewoon) = .beslotenVennootschap ∧
    vereniging (.leden (opgeroepen 6) 9 10 false none .gewoon) = .vereniging ∧
    vereniging (.leden (opgeroepen 7) 8 10 false none .gewoon) = .vereniging ∧
    vereniging (.leden (opgeroepen 7) 10 10 false none .uitgesloten) = .vereniging ∧
    vereniging (.leden (opgeroepen 7) 10 10 true none .uitgesloten) = .beslotenVennootschap ∧
    vereniging (.aandeelhouders { stemming := { voor := 9, uitgebracht := 10 } } {} true true) = .vereniging ∧
    nv { voor := 6, uitgebracht := 10 } true = .beslotenVennootschap ∧ nv { voor := 5, uitgebracht := 10 } true = .naamlozeVennootschap ∧
    nv { voor := 6, uitgebracht := 10 } false = .naamlozeVennootschap ∧
    nv { voor := 10, uitgebracht := 10, vertegenwoordigd := 100, geplaatst := 100 } false = .beslotenVennootschap ∧
    bv 6 true false false = .naamlozeVennootschap ∧ bv 5 true false false = .beslotenVennootschap ∧
    bv 6 false false true = .beslotenVennootschap ∧ bv 6 false true true = .naamlozeVennootschap ∧
    bv 6 false true false = .beslotenVennootschap ∧
    stichting true = .beslotenVennootschap ∧ stichting false = .stichting ∧
    ((o .cooperatie .beslotenVennootschap).metBesluit (.leden (opgeroepen 7) 9 10 false none .gewoon)).vormNa =
      .beslotenVennootschap ∧
    (OmzettingsbesluitVorm.stichtingsorgaan true).voldoet .stichting false = false ∧
    (OmzettingsbesluitVorm.stichtingsorgaan true).voldoet .vereniging true = false ∧
    (OmzettingsbesluitVorm.leden true 9 10 false none .gewoon).voldoet .stichting true = false := by decide

end Wetgeving.BurgerlijkWetboek
