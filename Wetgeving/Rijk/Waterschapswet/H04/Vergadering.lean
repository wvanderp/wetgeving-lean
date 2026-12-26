import Wetgeving.Rijk.Gemeentewet.H03.Vergadering
import Wetgeving.Rijk.Gemeentewet.Samenhang.Rechtsvordering
import Wetgeving.Rijk.Waterschapswet.H04.Vereisten

/-!
# Waterschapswet, hoofdstuk IV § 5: de vergadering van het algemeen bestuur (art. 35–39 en 45)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

De feiten over een stemming of een belang zijn dezelfde begrippen als in de Gemeentewet (`raad` is daar het algemeen bestuur, `college` het dagelijks bestuur). De wet regelt veel minder dan de Gemeentewet: oproeping, quorum om te openen, stemming bij
staking en het reglement van orde laat zij aan het reglement van het waterschap over. Art. 37 is vervallen; vanaf 1 januari 2027 krijgt het nummer een nieuwe inhoud (`H04/DigitaalVergaderen.lean`).
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 35 en 36: openbaarheid -/

/-- Art. 35 lid 2: de deuren gaan dicht als ten minste een vijfde van wie de presentielijst tekende het vraagt, of als de voorzitter het nodig vindt. -/
@[artikel "35" 2]
def art35_lid2_deurenDicht (getekend verzoekers : Nat) (voorzitterOordeeltNodig : Bool) : Bool := decide (getekend ≤ 5 * verzoekers) && decide (0 < verzoekers) || voorzitterOordeeltNodig

/-- Art. 35 lid 1–3: is de vergadering besloten? Dat beslist het algemeen bestuur zelf, nadat de deuren dicht zijn. -/
@[artikel "35" 1, artikel "35" 2, artikel "35" 3]
def art35_besloten (deurenDicht bestuurBeslistBesloten : Bool) : Bool := deurenDicht && bestuurBeslistBesloten

/-- Art. 35 lid 4: over een besloten vergadering geldt geheimhouding tot het algemeen bestuur haar opheft. -/
@[artikel "35" 4]
def art35_lid4_geheimhouding (besloten opgeheven : Bool) : Bool := besloten && !opgeheven

/-- Art. 35 lid 5: het aparte verslag is pas openbaar als de geheimhouding is opgeheven. -/
@[artikel "35" 5]
def art35_lid5_verslagOpenbaar (besloten opgeheven : Bool) : Bool := !art35_lid4_geheimhouding besloten opgeheven

/-- De vier geborgde leden kunnen in het kleinste algemeen bestuur samen de deuren laten sluiten, maar niet dicht houden. Bij eenentwintig aanwezigen zijn er vijf nodig. -/
theorem art35_vijfde (v o : Bool) : art35_lid2_deurenDicht 18 4 false = true ∧ art35_lid2_deurenDicht 18 3 false = false ∧ art35_lid2_deurenDicht 20 4 false = true ∧ art35_lid2_deurenDicht 21 4 false = false ∧ art35_lid2_deurenDicht 0 0 false = false ∧
    art35_lid2_deurenDicht 18 0 true = true ∧ art35_besloten (art35_lid2_deurenDicht 18 4 v) false = false ∧ art35_lid5_verslagOpenbaar true o = o ∧ art35_lid5_verslagOpenbaar false o = true := by cases v <;> cases o <;> decide

/-- Art. 36: over toelating van leden, begroting en jaarrekening, belastingen en de benoeming of het ontslag van dagelijks bestuurders kan nooit besloten worden vergaderd. Over de voorzitter (`voorzitter`) wel. -/
@[artikel "36"]
def art36_magBesloten (o : Gemeentewet.Art24_Onderwerp) (voorzitter : Bool := false) : Bool :=
  match o with
  | .toelatingNieuweLeden | .begrotingOfJaarrekening | .invoerenWijzigenAfschaffenBelasting => false
  | .benoemingOfOntslagWethouder => voorzitter
  | .ander => true

/-- **De waterschapsbelasting wordt altijd in het openbaar vastgesteld**, ook als iedereen de deuren dicht wil. De aanbeveling voor een voorzitter mag achter gesloten deuren. -/
theorem art36_belasting (v : Bool) : art36_magBesloten .invoerenWijzigenAfschaffenBelasting v = false ∧ art36_magBesloten .begrotingOfJaarrekening v = false ∧ art36_magBesloten .toelatingNieuweLeden v = false ∧
    art36_magBesloten .benoemingOfOntslagWethouder v = v ∧ art36_magBesloten .ander v = true := by cases v <;> decide

/-! ## Art. 38–38c: stemmen -/

/-- Art. 38: een lid stemt "zonder last", ook als een organisatie hem heeft benoemd. -/
@[artikel "38"]
def art38_stem {S : Type} (eigenKeuze : S) (_opdracht : Option S) : S := eigenKeuze

/-- **De organisatie die een geborgd lid benoemt, kan hem niet opdragen hoe hij stemt.** -/
theorem art38_geborgd {S : Type} (eigen opdracht : S) (c : Categorie) (_ : c.toegang = .benoemingDoorOrganisatie) : art38_stem eigen (some opdracht) = eigen := rfl

/-- Art. 38a lid 1, 4 en 5: moet het lid zich onthouden van beraadslaging en stemming? Niet bij de toelating na een periodieke verkiezing. -/
@[artikel "38a" 1, artikel "38a" 4, artikel "38a" 5]
def art38a_moetOnthouden (b : Gemeentewet.Art28_Band) : Bool := (b.persoonlijk || b.vertegenwoordiger || b.rekeningVanEigenLichaam || b.kandidaatOpVoordracht) && !b.toelatingNaPeriodiekeVerkiezing

/-- Art. 38a lid 2: art. 2:4 Awb geldt niet voor beraadslaging en stemming; alleen lid 1 telt. -/
@[artikel "38a" 2]
def art38a_lid2_magMeestemmen (b : Gemeentewet.Art28_Band) (_awb : Awb.Art2_4_Medewerker) : Bool := !art38a_moetOnthouden b

/-- **Een boer in het bestuur mag meestemmen over het tarief voor alle boeren**: dat raakt hem, maar niet persoonlijk in de zin van lid 1, en art. 2:4 Awb telt niet. Over een vergunning voor zijn eigen sloot mag hij dat niet. -/
theorem art38a_belang : (∃ m : Awb.Art2_4_Medewerker, Awb.art2_4_nageleefd false [m] = false ∧ art38a_lid2_magMeestemmen {} m = true ∧ art38a_lid2_magMeestemmen { persoonlijk := true } m = false) ∧
    [({ vertegenwoordiger := true } : Gemeentewet.Art28_Band), { rekeningVanEigenLichaam := true }, { kandidaatOpVoordracht := true }].all art38a_moetOnthouden = true ∧
    art38a_moetOnthouden { persoonlijk := true, toelatingNaPeriodiekeVerkiezing := true } = false := ⟨⟨⟨true, true⟩, by decide⟩, by decide, by decide⟩

/-- Art. 38a lid 3: wie een stembriefje inlevert, neemt deel, ook als het niet goed is ingevuld. -/
@[artikel "38a" 3]
def deelgenomen (s : Gemeentewet.Stemming) : Nat := s.voor + s.tegen + s.onbehoorlijk

/-- Art. 38b: de stemming is geldig als meer dan de helft van de leden die mogen meestemmen, heeft deelgenomen. Lid 2 zondert een nieuwe stemming en de vergadering na een niet geopende vergadering uit. -/
@[artikel "38b" 1, artikel "38b" 2]
def art38b_geldig (s : Gemeentewet.Stemming) (uitzondering : Option Gemeentewet.Art29_Uitzondering := none) : Bool := uitzondering.isSome || decide (s.zitting - s.onthouden < 2 * deelgenomen s)

/-- Art. 38c: de volstrekte meerderheid "van hen die een stem hebben uitgebracht"; een niet behoorlijk ingevuld briefje is geen stem. -/
@[artikel "38c" 1, artikel "38c" 2]
def art38c_meerderheid (s : Gemeentewet.Stemming) : Bool := decide (s.voor + s.tegen < 2 * s.voor)

/-- Art. 38b en 38c: is de beslissing tot stand gekomen? Bij staking niet; een regel voor uitstel, herstemming of loting geeft de wet niet. -/
@[artikel "38b" 1, artikel "38c" 1]
def beslissingGenomen (s : Gemeentewet.Stemming) (uitzondering : Option Gemeentewet.Art29_Uitzondering := none) : Bool := art38b_geldig s uitzondering && art38c_meerderheid s

/-- **In een algemeen bestuur van dertig kunnen de stemmen staken, en dan is er geen besluit.** Zestien leden moeten meedoen; negen kunnen zo een besluit nemen. Wie een ongeldig briefje inlevert, telt mee voor de geldigheid. -/
theorem beslissing_grenzen : beslissingGenomen ⟨30, 30, 0, 15, 15, 0⟩ = false ∧ beslissingGenomen ⟨30, 30, 0, 9, 7, 0⟩ = true ∧ beslissingGenomen ⟨30, 30, 0, 9, 6, 0⟩ = false ∧ beslissingGenomen ⟨30, 30, 0, 9, 6, 1⟩ = true ∧ beslissingGenomen ⟨30, 30, 1, 8, 7, 0⟩ = true ∧
    beslissingGenomen ⟨30, 30, 0, 2, 1, 0⟩ (some .eerderOngeldig) = true ∧ beslissingGenomen ⟨30, 30, 0, 2, 1, 0⟩ (some .tweedeVergadering) = true := by decide

/-! ## Art. 39 en 45: onschendbaarheid, en het dagelijks bestuur -/

/-- Art. 39, en via art. 45 voor het dagelijks bestuur: is wie meedoet aan de beraadslaging beschermd voor wat hij in de vergadering zei of schriftelijk overlegde? Tegen vervolging en aansprakelijkheid, niet tegen getuigen. -/
@[artikel "39", artikel "45"]
def onschendbaar (neemtDeelAanBeraadslaging : Bool) (plaats : Gemeentewet.Uitlatingsplaats) (a : Gemeentewet.Aanspraak) : Bool := neemtDeelAanBeraadslaging && plaats != .elders && a != .getuigenis

/-- **Een bestuurslid van een waterschap kan door de rechter worden gedwongen te getuigen over het debat, een raadslid niet.** Art. 22 Gemeentewet noemt het getuigenis van art. 165 Rv; art. 39 heeft die woorden niet. -/
theorem art39_welGetuigen (g : WetboekVanBurgerlijkeRechtsvordering.Getuige) (a : Gemeentewet.Aanspraak) : (g.moetVerklaren && !onschendbaar true .raad .getuigenis) = g.moetVerklaren ∧ Gemeentewet.moetGetuigenOverBeraad g .raad = false ∧
    (onschendbaar true .raad a = Gemeentewet.onschendbaar true .raad a ↔ a ≠ .getuigenis) ∧ onschendbaar true .college a = Gemeentewet.onschendbaar true .college a ∧ onschendbaar true .elders a = false ∧ onschendbaar false .raad a = false := by
  refine ⟨by simp [onschendbaar], (Gemeentewet.art22_getuigen g).1, ?_, ?_, ?_, ?_⟩ <;> cases a <;> decide

/-- Art. 45: is een beslissing van het dagelijks bestuur tot stand gekomen? Art. 38b en 38c gelden overeenkomstig, dus zonder doorslaggevende stem van de voorzitter. -/
@[artikel "45"]
def beslissingDagelijksBestuur (s : Gemeentewet.Stemming) : Bool := beslissingGenomen s

/-- **Staken de stemmen in het dagelijks bestuur, dan is er geen besluit; in een college van burgemeester en wethouders beslist dan de voorzitter.** Het reglement van het waterschap kan dat anders regelen. -/
theorem dagelijksBestuur_geenDoorslag (voorzitterVoor : Bool) : beslissingDagelijksBestuur ⟨4, 4, 0, 2, 2, 0⟩ = false ∧ Gemeentewet.art59_aangenomen ⟨2, 2⟩ ⟨2, 2⟩ voorzitterVoor = voorzitterVoor ∧ beslissingDagelijksBestuur ⟨5, 5, 0, 3, 2, 0⟩ = true ∧
    beslissingDagelijksBestuur ⟨5, 5, 0, 2, 0, 0⟩ = false := by cases voorzitterVoor <;> decide

/-- Art. 45, tweede zin: welke artikelen ook gelden voor een dagelijks bestuurder die met ontheffing van buiten het algemeen bestuur is benoemd. -/
@[artikel "45"]
def art45_vanBuiten (metOntheffingBenoemd : Bool) : List String := ["38", "38a", "38b", "38c", "39"] ++ if metOntheffingBenoemd then ["31", "33", "34"] else []

/-- Wie van buiten komt, moet dus ook ingezetene zijn, de eed afleggen en zich aan de verboden houden. De openbaarheid van art. 35 geldt voor niemand in het dagelijks bestuur. -/
theorem art45_verschil (m : Bool) : (art45_vanBuiten true).filter (!(art45_vanBuiten false).contains ·) = ["31", "33", "34"] ∧ (art45_vanBuiten m).contains "35" = false ∧ (art45_vanBuiten m).contains "39" = true ∧
    Eedplichtige.dagelijksBestuurderVanBuiten.bij = Eedplichtige.bestuurslid.bij := by cases m <;> decide

end Wetgeving.Waterschapswet
