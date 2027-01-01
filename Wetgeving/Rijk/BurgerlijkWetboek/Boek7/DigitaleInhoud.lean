import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Bedenktijd
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KoopGebreken

/-!
# Burgerlijk Wetboek Boek 7, titel 1AA: levering van digitale inhoud en digitale diensten (art. 7:50aa–7:50ap)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wanneer iets digitaals niet aan de overeenkomst beantwoordt (art. 7:50ad–7:50af lid 1), staat in `Conformiteit.lean`, samen met de bijna gelijke regels over consumentenkoop. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Wanneer de titel geldt (art. 7:50aa en 7:50ab) -/

/-- Wat de consument tegenover het digitale stelt (art. 7:50aa onder f en 7:50ab lid 1). -/
@[artikel "7:50aa", artikel "7:50ab" 1]
inductive DigitaleTegenprestatie where
  /-- Een prijs in geld. -/
  | prijs (centen : Nat)
  /-- Een digitale weergave van waarde, zoals tegoed in een app; de waarde in centen. -/
  | weergaveVanWaarde (waarde : Nat)
  /-- Persoonsgegevens (art. 4 AVG). `alleenNodig`: de handelaar gebruikt ze uitsluitend om te leveren of aan de wet te voldoen. -/
  | persoonsgegevens (alleenNodig : Bool)
  | niets
  deriving DecidableEq, Repr

vereist AVG art "4" voor DigitaleTegenprestatie omdat "art. 7:50aa onder g: wat persoonsgegevens zijn"

namespace DigitaleTegenprestatie

/-- Betaalt de consument met geld of een digitale weergave van waarde? -/
@[artikel "7:50aa", artikel "7:50ab" 1]
def betaald : DigitaleTegenprestatie → Bool
  | .prijs _ | .weergaveVanWaarde _ => true
  | _ => false

/-- Art. 7:50ab lid 1 onder a en b: telt de tegenprestatie voor deze titel? Bij persoonsgegevens rekent de titel zoals art. 6:230h lid 1. -/
@[artikel "7:50ab" 1]
def telt : DigitaleTegenprestatie → Bool
  | .prijs p => (Consumentenprestatie.prijs p).telt
  | .weergaveVanWaarde _ => true
  | .persoonsgegevens nodig => (Consumentenprestatie.persoonsgegevens true nodig).telt
  | .niets => false

end DigitaleTegenprestatie

/-- Overeenkomsten waarvoor de titel niet geldt (art. 7:50ab lid 3). -/
@[artikel "7:50ab" 3]
inductive DigitaleUitzondering where
  /-- a: een andere dienst, ook als die digitaal tot stand komt of wordt doorgegeven, zoals een vertaling per e-mail. -/
  | andereDienst
  /-- b: een elektronische communicatiedienst. `nummeronafhankelijk`: een interpersoonlijke dienst zonder telefoonnummers, zoals een chatapp. -/
  | communicatiedienst (nummeronafhankelijk : Bool)
  /-- c -/ | gezondheidszorg
  /-- d: weddenschappen met geldinzet, langs elektronische weg en op individueel verzoek. -/ | kansspel
  /-- e -/ | financieleDienst
  /-- f: software met een vrije en open licentie. `alleenVerbetering`: persoonsgegevens dienen uitsluitend om die software veiliger, compatibel of interoperabel te maken. -/
  | openSoftware (alleenVerbetering : Bool)
  /-- g: beschikbaar gesteld aan het grote publiek als onderdeel van een optreden of evenement, anders dan door signalen over te brengen. -/ | optreden
  /-- h: hergebruik van overheidsinformatie, geleverd door een Nederlands overheidsorgaan. -/ | overheidsinformatie
  deriving DecidableEq, Repr

/-- Art. 7:50ab lid 3: valt de overeenkomst buiten de titel? Open software alleen als de consument er niet voor betaalt. -/
@[artikel "7:50ab" 3]
def DigitaleUitzondering.geldt (u : DigitaleUitzondering) (t : DigitaleTegenprestatie) : Bool := match u with
  | .communicatiedienst n => !n
  | .openSoftware v => !t.betaald && v
  | _ => true

/-- Een overeenkomst over iets digitaals (art. 7:50ab). -/
@[artikel "7:50ab" 1, artikel "7:50ab" 2, artikel "7:50ab" 4]
structure DigitaalContract where
  consument : Partij := ⟨true, false⟩
  handelaar : Partij := ⟨false, true⟩
  aanbod : DigitaalAanbod := { gegevens := true }
  tegenprestatie : DigitaleTegenprestatie
  /-- Lid 1 onder c: het gaat om een drager, zoals een dvd, die uitsluitend dient als drager van digitale inhoud. -/
  alleenDrager : Bool := false
  /-- Lid 2: het digitale hoort bij een zaak. -/
  bijZaak : Option DigitaalElement := none
  uitzondering : Option DigitaleUitzondering := none
  /-- Lid 4: het contract omvat ook een internettoegangsdienst of een nummergebaseerde communicatiedienst. -/
  metInternetOfTelefonie : Bool := false
  deriving DecidableEq, Repr

namespace DigitaalContract

/-- Art. 7:50ab lid 1–3: valt het digitale deel van de overeenkomst onder titel 1AA? Bij een gemengd contract geldt de titel alleen voor dat deel (lid 4).
Leeskeuze: lid 1 onder c noemt voor een drager geen betaling of gegevens, en staat naast onder a en b; een gratis dvd valt er dus onder. Andere lezing: ook voor een drager is een tegenprestatie van onder a of b nodig. -/
@[artikel "7:50ab" 1, artikel "7:50ab" 2, artikel "7:50ab" 3, artikel "7:50ab" 4]
def onderTitel (c : DigitaalContract) : Bool :=
  c.consument.consument && c.handelaar.inBeroepOfBedrijf && (c.aanbod.digitaleInhoud || c.aanbod.digitaleDienst) && (c.alleenDrager || c.tegenprestatie.telt) && !c.bijZaak.any (·.onderKoop) && !c.uitzondering.any (·.geldt c.tegenprestatie)

/-- Art. 7:50ab lid 1 onder c en lid 4: geldt dit artikel van de titel? Voor een drager niet art. 7:50ac en 7:50ah, en bij een pakket met internet of telefonie niet art. 7:50al. -/
@[artikel "7:50ab" 1, artikel "7:50ab" 4]
def artikelGeldt (c : DigitaalContract) (artikel : String) : Bool := c.onderTitel && !(c.alleenDrager && ["ac", "ah"].contains artikel) && !(c.metInternetOfTelefonie && artikel == "al")

end DigitaalContract

/-- **Een gratis app die je gegevens verkoopt, valt onder de regels; een gratis app die ze alleen gebruikt om te werken niet.** Dat is dezelfde grens als bij de consumentenregels van Boek 6. -/
theorem art7_50ab_gratisApp (n : Bool) (r : Consumentenregel) (h : art6_230w_paragraaf6 r = false) : ({ tegenprestatie := .persoonsgegevens n } : DigitaalContract).onderTitel = !n ∧ ({ soort := .digitaleInhoud, prestatie := .persoonsgegevens true n } : Consumentencontract).regelGeldt r = !n ∧ ({ tegenprestatie := .niets } : DigitaalContract).onderTitel = false ∧
    ({ tegenprestatie := .weergaveVanWaarde 500 } : DigitaalContract).onderTitel = true ∧ ({ tegenprestatie := .prijs 500, consument := ⟨true, true⟩ } : DigitaalContract).onderTitel = false ∧ ({ tegenprestatie := .prijs 500, handelaar := ⟨true, false⟩ } : DigitaalContract).onderTitel = false := by
  cases n
  · exact ⟨rfl, (art6_230h_gratisApp r h).1, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, (art6_230h_gratisApp r h).2, rfl, rfl, rfl, rfl⟩

/-- **Een chatapp valt eronder, een telefoonabonnement niet**; open software alleen buiten de titel als zij gratis is en de gegevens alleen dienen om haar te verbeteren. -/
theorem art7_50ab_lid3_uitzonderingen : let c (t : DigitaleTegenprestatie) (u : DigitaleUitzondering) : DigitaalContract := { tegenprestatie := t, uitzondering := some u }
    (c (.prijs 500) (.communicatiedienst true)).onderTitel = true ∧ (c (.prijs 500) (.communicatiedienst false)).onderTitel = false ∧ (c (.prijs 500) (.openSoftware true)).onderTitel = true ∧ (c (.persoonsgegevens false) (.openSoftware true)).onderTitel = false ∧ (c (.persoonsgegevens false) (.openSoftware false)).onderTitel = true ∧
    [DigitaleUitzondering.andereDienst, .gezondheidszorg, .kansspel, .financieleDienst, .optreden, .overheidsinformatie].map (fun u => (c (.prijs 500) u).onderTitel) = [false, false, false, false, false, false] := by decide

/-- **Iets digitaals bij een zaak valt onder de koop of onder deze titel, nooit onder beide.** De besturing van een horloge volgt de koop, een los gekochte app deze titel. -/
theorem art7_50ab_lid2_nooitBeide (c : DigitaalContract) (e : DigitaalElement) (h : c.bijZaak = some e) : (c.onderTitel && e.onderKoop) = false ∧ ({ tegenprestatie := .prijs 500, bijZaak := some { meegeleverd := some false } } : DigitaalContract).onderTitel = true ∧
    ({ tegenprestatie := .prijs 500, bijZaak := some { meegeleverd := none } } : DigitaalContract).onderTitel = false := by
  refine ⟨?_, by decide, by decide⟩
  cases he : e.onderKoop <;> simp [DigitaalContract.onderTitel, h, he]

/-- Art. 7:5a lid 2: sluit dit lid de titel over koop uit? Alleen bij "overeenkomsten tussen een consument en een handelaar", voor levering van digitale inhoud of diensten (a) en voor een drager die alleen daarvoor dient (b). Hoort het digitale bij een zaak die volgens lid 1 onder de koop valt, dan niet, ook niet als het op een drager wordt meegeleverd: dan is de overeenkomst er een over die zaak, niet over de drager.
Voor andere partijen beslissen de gewone regels, zoals art. 7:1 en 7:47. -/
@[artikel "7:5a" 1, artikel "7:5a" 2]
def DigitaalContract.kooptitelUitgesloten (c : DigitaalContract) : Bool :=
  c.consument.consument && c.handelaar.inBeroepOfBedrijf && (c.aanbod.digitaleInhoud || c.aanbod.digitaleDienst) && !c.bijZaak.any (·.onderKoop)

/-- **Koopt een bedrijf een dvd, of verkoopt een particulier er een, dan gelden de gewone regels over koop**; alleen bij een consument die van een handelaar koopt, sluit art. 7:5a lid 2 die uit. -/
theorem art7_5a_lid2_bedrijf (d : Bool) : let c : DigitaalContract := { tegenprestatie := .prijs 1500, alleenDrager := d }
    c.kooptitelUitgesloten = true ∧ { c with consument := ⟨true, true⟩ }.kooptitelUitgesloten = false ∧ { c with handelaar := ⟨true, false⟩ }.kooptitelUitgesloten = false ∧ { c with aanbod := {} }.kooptitelUitgesloten = false := by cases d <;> decide

/-- **De schijf met de software die een apparaat nodig heeft, volgt de koop van het apparaat** (art. 7:5a lid 1 onder a en 7:50ab lid 2 onder a). Een schijf die er los bij is gekocht, valt onder titel 1AA. Hoort het digitale volgens lid 1 bij de koop, dan sluit lid 2 de kooptitel nooit uit. -/
theorem art7_5a_schijfBijApparaat (c : DigitaalContract) (h : c.bijZaak.any (·.onderKoop) = true) : c.kooptitelUitgesloten = false ∧
    (let schijf : DigitaalContract := { tegenprestatie := .prijs 1500, alleenDrager := true, bijZaak := some {} }; let los := { schijf with bijZaak := some { meegeleverd := some false } }
     (schijf.kooptitelUitgesloten, schijf.onderTitel) = (false, false) ∧ (los.kooptitelUitgesloten, los.onderTitel) = (true, true)) := by
  refine ⟨?_, by decide⟩
  simp [DigitaalContract.kooptitelUitgesloten, h]

/-- **Voor een film op dvd zegt geen van beide titels wanneer zij geleverd moet zijn.** Titel 1AA sluit art. 7:50ac en 7:50ah uit voor dragers, en art. 7:5a lid 2 sluit de hele kooptitel uit, dus ook de levertijd van art. 7:9 lid 4 en het verzuim van art. 7:19a. Alleen de algemene regels van Boek 6 blijven over. -/
theorem art7_50ab_dvd : let dvd : DigitaalContract := { tegenprestatie := .prijs 1500, alleenDrager := true }
    dvd.artikelGeldt "ac" = false ∧ dvd.artikelGeldt "ah" = false ∧ dvd.kooptitelUitgesloten = true ∧ dvd.artikelGeldt "ai" = true ∧ { dvd with bijZaak := some {} }.kooptitelUitgesloten = false ∧ { dvd with bijZaak := some {}, alleenDrager := false }.kooptitelUitgesloten = false ∧ { dvd with alleenDrager := false }.artikelGeldt "ac" = true ∧
    ({ tegenprestatie := .prijs 1500, metInternetOfTelefonie := true } : DigitaalContract).artikelGeldt "al" = false ∧ ({ tegenprestatie := .prijs 1500, metInternetOfTelefonie := true } : DigitaalContract).artikelGeldt "ai" = true ∧ ({ tegenprestatie := .prijs 1500 } : DigitaalContract).artikelGeldt "al" = true := by decide

/-- **Een gratis dvd valt naar de letter onder de titel, een gratis download niet**: lid 1 onder c vraagt voor een drager geen tegenprestatie. Voor de levering geldt de titel ook dan niet. -/
theorem art7_50ab_lid1_gratisDrager : let dvd : DigitaalContract := { tegenprestatie := .niets, alleenDrager := true }
    dvd.onderTitel = true ∧ dvd.artikelGeldt "ai" = true ∧ dvd.artikelGeldt "ah" = false ∧ { dvd with alleenDrager := false }.onderTitel = false ∧ { dvd with consument := ⟨true, true⟩ }.onderTitel = false ∧ { dvd with uitzondering := some .overheidsinformatie }.onderTitel = false := by decide

/-- Art. 7:50ab lid 5: blijft de consument gebonden als hij zijn toestemming voor persoonsgegevens intrekt (art. 7 lid 3 AVG)? Alleen als hij ook betaalt. -/
@[artikel "7:50ab" 5]
def art7_50ab_lid5_gebonden (t : DigitaleTegenprestatie) (toestemmingIngetrokken : Bool) : Bool := !toestemmingIngetrokken || t.betaald

vereist AVG art "7" lid 3 voor art7_50ab_lid5_gebonden omdat "art. 7:50ab lid 5: het intrekken van toestemming"

/-- **Wie met zijn gegevens betaalde, is met het intrekken van zijn toestemming ook van het contract af; een betaald abonnement loopt door.** -/
theorem art7_50ab_lid5_intrekken (n : Bool) (p : Nat) (t : DigitaleTegenprestatie) : art7_50ab_lid5_gebonden (.persoonsgegevens n) true = false ∧ art7_50ab_lid5_gebonden (.prijs p) true = true ∧ art7_50ab_lid5_gebonden (.weergaveVanWaarde p) true = true ∧ art7_50ab_lid5_gebonden t false = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Leveren (art. 7:50ac en 7:50ah) -/

/-- Wat de handelaar deed om te leveren (art. 7:50ac lid 2). -/
@[artikel "7:50ac" 2]
structure DigitaleLevering where
  /-- Het digitale zelf is beschikbaar gesteld of toegankelijk gemaakt, voor de consument of een faciliteit die hij koos. -/
  toegankelijk : Bool := false
  /-- Een geschikt middel voor toegang of download is er, zoals een code. -/
  middelVoorToegang : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:50ac lid 2: heeft de handelaar geleverd? Bij inhoud is een middel voor toegang genoeg (onder a), bij een dienst moet die zelf toegankelijk zijn (onder b). -/
@[artikel "7:50ac" 1, artikel "7:50ac" 2]
def DigitaleLevering.voldoet (l : DigitaleLevering) (a : DigitaalAanbod) : Bool := l.toegankelijk || (l.middelVoorToegang && a.digitaleInhoud && !a.digitaleDienst)

/-- Art. 7:50ac lid 1: de laatste dag om te leveren: onverwijld na het sluiten, of wanneer anders is afgesproken. Leeskeuze: zonder afspraak is "onverwijld" de dag van het sluiten zelf. -/
@[artikel "7:50ac" 1]
def art7_50ac_uiterlijk (gesloten : Dag) (afgesproken : Option Dag) : Dag := afgesproken.getD gesloten

/-- **Een downloadcode is levering van een spel, maar een wachtwoord voor een dienst die plat ligt niet.** Een webwinkel heeft voor een boek dertig dagen, voor een e-book geen. -/
theorem art7_50ac_code (d a : Dag) : ({ middelVoorToegang := true } : DigitaleLevering).voldoet { gegevens := true } = true ∧ ({ middelVoorToegang := true } : DigitaleLevering).voldoet { bewerkenOfToegang := true } = false ∧ ({ toegankelijk := true } : DigitaleLevering).voldoet { delenMetGebruikers := true } = true ∧
    ({} : DigitaleLevering).voldoet { gegevens := true } = false ∧ art7_50ac_uiterlijk d none = d ∧ art7_9_lid4_uiterlijk d none = d + 30 ∧ art7_50ac_uiterlijk d (some a) = a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 7:50ah lid 1 en 2: digitale inhoud of een dienst die niet op tijd komt, als tekortkoming van Boek 6. Hetzelfde stelsel als art. 7:19a: aanmanen met een redelijke termijn, tenzij de handelaar niet zal leveren (a) of het tijdstip essentieel was (b). Dat de consument het tijdstip alleen noemde, is hier niet genoeg: het moet zijn
afgesproken of duidelijk blijken. `zalNietLeveren`: de dag waarop hij verklaarde, of duidelijk bleek, dat hij niet zal leveren. Dan mag de consument "onmiddellijk" ontbinden, dus ook voordat de levertijd om is (`LateLevering.tekortkoming`, met art. 6:80 lid 1 onder b). -/
@[artikel "7:50ah" 1, artikel "7:50ah" 2]
def art7_50ah_late (uiterlijk : Dag) (geleverd : Option Dag) (aanmaning : Option (Bezorging × Dag × Bool)) (zalNietLeveren : Option Dag) (tijdstipEssentieel : Bool) : Tekortkoming :=
  ({ uiterlijk := uiterlijk, geleverd := geleverd, aanmaning := aanmaning, geweigerd := zalNietLeveren, termijnEssentieel := tijdstipEssentieel } : LateLevering).tekortkoming

/-- **De livestream van de finale moet er tijdens de finale zijn**; een e-book dat er de volgende dag nog niet is, vraagt eerst om een aanmaning. -/
theorem art7_50ah_livestream : let b : Bezorging := ⟨some 102, 102, false, none⟩
    (art7_50ah_late 100 none none none true).magOntbinden 101 true = true ∧ (art7_50ah_late 100 none none none false).magOntbinden 101 true = false ∧ (art7_50ah_late 100 none (some (b, 105, true)) none false).magOntbinden 106 true = true ∧
    (art7_50ah_late 100 none (some (b, 105, true)) none false).magOntbinden 105 true = false ∧ (art7_50ah_late 100 none none (some 100) false).magOntbinden 100 true = true ∧ (art7_50ah_late 100 (some 100) none none true).magOntbinden 101 true = false := by decide

/-- **Zegt de aanbieder vijf dagen van tevoren dat het spel er niet komt, dan hoeft de klant de leverdag niet af te wachten.** Vóór die mededeling kan hij nog niet weg, en zonder mededeling ook op de dag erna niet. -/
theorem art7_50ah_lid2_vooraf : let t (zegtNee : Option Dag) := art7_50ah_late 100 none none zegtNee false
    [94, 95, 96, 100, 101].map ((t (some 95)).magOntbinden · true) = [false, true, true, true, true] ∧ [95, 96, 101].map ((t none).magOntbinden · true) = [false, false, false] ∧ (t (some 102)).magOntbinden 101 true = false ∧ (t (some 102)).magOntbinden 102 true = true := by decide

/-! ## Bewijs, aansprakelijkheid en verjaring (art. 7:50af en 7:50ag) -/

/-- De feiten over wie iets moet bewijzen (art. 7:50af lid 3–5). -/
@[artikel "7:50af" 3, artikel "7:50af" 4, artikel "7:50af" 5]
structure DigitaalBewijs where
  geleverd : Dag
  /-- De dag waarop het gebrek kenbaar werd. -/
  gebleken : Dag
  /-- Lid 4 a: de handelaar toont aan dat de digitale omgeving van de consument niet compatibel is. -/
  omgevingOngeschikt : Bool := false
  /-- Lid 4 b: hij vertelde vóór het sluiten duidelijk wat technisch nodig was. -/
  eisenVoorafVerteld : Bool := false
  /-- Lid 5: de consument liet de handelaar niet, met zo min mogelijk ingrijpende middelen, nagaan of het aan zijn omgeving lag, terwijl dat kon en nodig was. -/
  weigertOnderzoek : Bool := false
  /-- Lid 5: de medewerkingsplicht was vóór het sluiten duidelijk verteld. -/
  medewerkingVoorafVerteld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:50af lid 3–5: moet de handelaar bewijzen dat het bij de levering goed was? Binnen een jaar wel, tenzij de omgeving niet deugt en hij de eisen vooraf had verteld, of de consument het onderzoek weigert terwijl hij die plicht kende. -/
@[artikel "7:50af" 3, artikel "7:50af" 4, artikel "7:50af" 5]
def DigitaalBewijs.handelaarBewijst (b : DigitaalBewijs) : Bool :=
  binnenJaarGebleken b.geleverd b.gebleken && !(b.omgevingOngeschikt && b.eisenVoorafVerteld) && !(b.weigertOnderzoek && b.medewerkingVoorafVerteld)

/-- **Doet het programma het niet, dan moet de aanbieder bewijzen dat het aan de computer van de klant ligt**, een jaar lang. Vertelde hij vooraf niet welke computer nodig was, dan helpt ook dat hem niet. -/
theorem art7_50af_computer (o w : Bool) : let b : DigitaalBewijs := { geleverd := Datum.nr ⟨2026, 3, 2⟩, gebleken := Datum.nr ⟨2027, 3, 2⟩ }
    b.handelaarBewijst = true ∧ { b with gebleken := Datum.nr ⟨2027, 3, 3⟩ }.handelaarBewijst = false ∧ { b with omgevingOngeschikt := o, weigertOnderzoek := w }.handelaarBewijst = true ∧ { b with omgevingOngeschikt := true, eisenVoorafVerteld := true }.handelaarBewijst = false ∧
    { b with weigertOnderzoek := true, medewerkingVoorafVerteld := true }.handelaarBewijst = false ∧ { b with eisenVoorafVerteld := true, medewerkingVoorafVerteld := true }.handelaarBewijst = true := by cases o <;> cases w <;> decide +kernel

/-- Art. 7:50af lid 3 onder a: wanneer is er geleverd, als de consument dat betwist? Alleen als de handelaar aantoont wat hij op die dag deed, en dat volgens art. 7:50ac lid 2 levering is. `none`: geen geslaagd bewijs. De uitzonderingen van lid 4 en 5 gelden hier niet: die gaan over het gebrek. -/
@[artikel "7:50af" 3]
def art7_50af_lid3_geleverdOp (aangetoond : Option (Dag × DigitaleLevering)) (a : DigitaalAanbod) : Option Dag := aangetoond.bind fun (d, l) => if l.voldoet a then some d else none

/-- **"Wij hebben de code gemaild" is niet genoeg: kan de winkel dat niet bewijzen, dan geldt het spel als niet geleverd** en kan de klant na een aanmaning weg (art. 7:50ah). Voor een dienst helpt het bewijs van alleen een wachtwoord niet. -/
theorem art7_50af_lid3_code : let aanmaning : Option (Bezorging × Dag × Bool) := some (⟨some 102, 102, false, none⟩, 105, true); let code : Option (Dag × DigitaleLevering) := some (100, { middelVoorToegang := true }); let weg (geleverd : Option Dag) := (art7_50ah_late 100 geleverd aanmaning none false).magOntbinden 106 true
    art7_50af_lid3_geleverdOp code { gegevens := true } = some 100 ∧ weg (art7_50af_lid3_geleverdOp code { gegevens := true }) = false ∧ weg (art7_50af_lid3_geleverdOp none { gegevens := true }) = true ∧ weg (art7_50af_lid3_geleverdOp code { bewerkenOfToegang := true }) = true := by decide

/-- Art. 7:50ag lid 2: de laatste dag om een vordering in te stellen: twee jaar na de levering, maar niet als de consument het gebrek toen niet kende en niet hoefde te kennen. `bekend`: de dag waarop hij het kende of behoorde te kennen. Leeskeuze: dan lopen de twee jaar vanaf die dag; de tekst zegt niet wat er
in dat geval geldt. -/
@[artikel "7:50ag" 2]
def art7_50ag_vorderenTot (geleverd : Dag) (bekend : Option Dag) : Option Dag := bekend.map fun b => ({ feit := max geleverd b, jaren := 2 } : Verjaringstermijn).laatsteDag

/-- **Een verborgen gebrek verjaart niet zolang de klant het niet kan weten.** Geleverd op 2 maart 2026 en meteen bekend: tot en met 2 maart 2028. Bleek het pas op 1 juni 2028, dan tot en met 1 juni 2030. Anders dan bij koop hoeft hij niet eerst binnen bekwame tijd te klagen: art. 6:89 geldt niet (art. 7:50ap lid 2). -/
theorem art7_50ag_verborgen (d : Dag) : let g := Datum.nr ⟨2026, 3, 2⟩
    art7_50ag_vorderenTot g (some g) = some (Datum.nr ⟨2028, 3, 2⟩) ∧ art7_50ag_vorderenTot g (some (Datum.nr ⟨2028, 6, 1⟩)) = some (Datum.nr ⟨2030, 6, 1⟩) ∧ art7_50ag_vorderenTot g (some (g - 5)) = some (Datum.nr ⟨2028, 3, 2⟩) ∧ art7_50ag_vorderenTot d none = none :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-! ## Wat de consument kan doen (art. 7:50ai) -/

/-- Een gebrek in iets digitaals (art. 7:50af lid 2, 7:50ag lid 1 en 7:50ai). -/
@[artikel "7:50af" 2, artikel "7:50ag" 1, artikel "7:50ai" 1, artikel "7:50ai" 2]
structure Digitaalgebrek where
  gebreken : List Conformiteitsgebrek
  /-- Art. 7:50af lid 2: een schending van rechten van derden beperkt het gebruik dat de consument mocht verwachten. -/
  rechtVanDerde : Bool := false
  tegenprestatie : DigitaleTegenprestatie
  /-- Lid 2: nakoming is onmogelijk. -/
  onmogelijk : Bool := false
  /-- Lid 2: zij kost de handelaar onevenredig veel, gelet op onder meer de waarde en de omvang van het gebrek. -/
  onevenredig : Bool := false
  deriving DecidableEq, Repr

namespace Digitaalgebrek

/-- Art. 7:50ag lid 1 en 7:50af lid 2: is de handelaar aansprakelijk voor dit gebrek? -/
@[artikel "7:50af" 2, artikel "7:50ag" 1]
def aansprakelijk (g : Digitaalgebrek) : Bool := g.gebreken.any (·.telt) || g.rechtVanDerde

/-- Art. 7:50ai lid 1 en 2: kan de consument nakoming eisen? -/
@[artikel "7:50ai" 1, artikel "7:50ai" 2]
def magNakoming (g : Digitaalgebrek) : Bool := g.aansprakelijk && !g.onmogelijk && !g.onevenredig

/-- Art. 7:50ai lid 4: is de tweede trap bereikt? a: nakoming kan niet; b–e: wat er bij de nakoming gebeurde, met dezelfde feiten als bij koop. Onder b vallen te laat, niet kosteloos of met ernstige overlast (lid 3). -/
@[artikel "7:50ai" 3, artikel "7:50ai" 4]
def tweedeTrap (g : Digitaalgebrek) (v : Herstelverloop) : Bool :=
  g.aansprakelijk && (g.onmogelijk || g.onevenredig || v.tekortInLid3 || v.nietVoltooid || v.geweigerd || v.mislukt || v.zeerErnstig || v.zalNietLukken)

/-- Art. 7:50ai lid 4 en 5: mag hij de prijs verminderen? Alleen als hij betaalt. -/
@[artikel "7:50ai" 4]
def magVerminderen (g : Digitaalgebrek) (v : Herstelverloop) : Bool := g.tweedeTrap v && g.tegenprestatie.betaald

/-- Art. 7:50ai lid 4 en 6: mag hij ontbinden? Wie betaalt, niet bij een gering gebrek; dat het gering is, moet de handelaar bewijzen. -/
@[artikel "7:50ai" 4, artikel "7:50ai" 6]
def magOntbinden (g : Digitaalgebrek) (v : Herstelverloop) (handelaarBewijstGering : Bool) : Bool := g.tweedeTrap v && !(g.tegenprestatie.betaald && handelaarBewijstGering)

/-- Art. 7:50ai lid 7 en 8: de dag waarop de overeenkomst is ontbonden: een schriftelijke verklaring aan de handelaar, volgens art. 6:267. -/
@[artikel "7:50ai" 7, artikel "7:50ai" 8]
def ontbondenOp (g : Digitaalgebrek) (v : Herstelverloop) (handelaarBewijstGering : Bool) (wijze : Ontbindingswijze) : Option Dag := if g.magOntbinden v handelaarBewijstGering then wijze.op else none

end Digitaalgebrek

/-- **Wie met gegevens betaalt, kan ook voor een klein gebrek weg, maar krijgt geen korting; wie geld betaalt, krijgt juist korting en kan niet weg.** Eerst mag de aanbieder het gebrek altijd oplossen, tenzij het heel ernstig is. -/
theorem art7_50ai_gegevens : let g (t : DigitaleTegenprestatie) : Digitaalgebrek := { gebreken := [⟨.gewoonGebruik, false, false⟩], tegenprestatie := t }; let mislukt : Herstelverloop := { mislukt := true }
    ((g (.prijs 900)).magNakoming, (g (.prijs 900)).magOntbinden {} false) = (true, false) ∧ ((g (.prijs 900)).magVerminderen mislukt, (g (.prijs 900)).magOntbinden mislukt true, (g (.prijs 900)).magOntbinden mislukt false) = (true, false, true) ∧
    ((g (.persoonsgegevens false)).magVerminderen mislukt, (g (.persoonsgegevens false)).magOntbinden mislukt true) = (false, true) ∧ { g (.prijs 900) with onevenredig := true }.magNakoming = false ∧ { g (.prijs 900) with onmogelijk := true }.magNakoming = false ∧
    { g (.prijs 900) with onevenredig := true }.magOntbinden {} false = true ∧ { g (.prijs 900) with onmogelijk := true }.magVerminderen {} = true ∧ (g (.prijs 900)).magOntbinden { zeerErnstig := true } false = true ∧ { g (.prijs 900) with gebreken := [] }.magNakoming = false ∧
    { g (.prijs 900) with gebreken := [], rechtVanDerde := true }.magNakoming = true ∧
    [Herstelverloop.mk true false false false false false, ⟨false, true, false, false, false, false⟩, ⟨false, false, true, false, false, false⟩, ⟨false, false, false, false, false, true⟩].map (g (.prijs 900)).magVerminderen = [true, true, true, true] := by decide

/-- Een ontbinding per telefoon werkt niet, een schriftelijke verklaring wel. -/
theorem art7_50ai_lid7_vorm (d : Dag) : let g : Digitaalgebrek := { gebreken := [⟨.gewoonGebruik, false, false⟩], tegenprestatie := .prijs 900, onmogelijk := true }; let b : Bezorging := ⟨some d, d, false, none⟩
    g.ontbondenOp {} false (.verklaring .schriftelijk b) = some d ∧ g.ontbondenOp {} false (.verklaring .mondeling b) = none ∧ { g with onmogelijk := false }.ontbondenOp {} false (.verklaring .schriftelijk b) = none := ⟨rfl, rfl, rfl⟩

/-- Art. 7:50ai lid 3 en 4 onder b: hoe de nakoming verliep, voor `Digitaalgebrek.tweedeTrap`. De handelaar moet het gebrek "binnen een redelijke termijn …, kosteloos en zonder ernstige overlast" verhelpen; anders dan art. 7:21 lid 3 noemt dit lid ook de kosten (`gerekend`, in centen). -/
@[artikel "7:50ai" 3, artikel "7:50ai" 4]
def art7_50ai_lid3_verloop (gerekend : Nat) (binnenRedelijkeTermijn ernstigeOverlast : Bool) : Herstelverloop := { tekortInLid3 := !(gerekend == 0 && art7_21_lid3_goed binnenRedelijkeTermijn ernstigeOverlast) }

/-- **Vraagt de aanbieder geld om zijn eigen fout te herstellen, dan mag de klant korting nemen of weg.** Hetzelfde geldt als het te lang duurt of ernstige overlast geeft. -/
theorem art7_50ai_lid3_kosteloos : let g : Digitaalgebrek := { gebreken := [⟨.gewoonGebruik, false, false⟩], tegenprestatie := .prijs 900 }; let v := art7_50ai_lid3_verloop
    [v 0 true false, v 1 true false, v 0 false false, v 0 true true].map (fun w => (g.magVerminderen w, g.magOntbinden w false)) = [(false, false), (true, true), (true, true), (true, true)] := by decide

/-- Art. 7:50ai lid 5: wat de consument betaalt voor een abonnement van `perioden` gelijke perioden waarvan er `gebrekkig` niet goed waren: alleen over die perioden daalt de prijs, in verhouding tot de waarde. -/
@[artikel "7:50ai" 5]
def art7_50ai_lid5_abonnement (prijsPerPeriode perioden gebrekkig waardeGeleverd waardeZonderGebrek : Nat) : Nat := prijsPerPeriode * (perioden - gebrekkig) + verminderdePrijs prijsPerPeriode waardeGeleverd waardeZonderGebrek * min gebrekkig perioden

/-- **Haperde een streamingdienst twee van de twaalf maanden en was hij toen de helft waard, dan kost het jaar elf maanden.** -/
theorem art7_50ai_streaming : art7_50ai_lid5_abonnement 1000 12 2 1 2 = 11000 ∧ art7_50ai_lid5_abonnement 1000 12 0 1 2 = 12000 ∧ art7_50ai_lid5_abonnement 1000 12 12 0 2 = 0 ∧ art7_50ai_lid5_abonnement 1000 12 20 1 2 = 6000 := by decide

/-! ## Na de ontbinding (art. 7:50aj, 7:50ak en 7:50ao) -/

/-- Art. 7:50aj lid 1: wat de handelaar na ontbinding terugbetaalt: alle betaalde bedragen, ook voor de tijd waarin alles goed was. -/
@[artikel "7:50aj" 1]
def art7_50aj_terug (betaald : Nat) : Nat := betaald

/-- Art. 16 lid 1 van Richtlijn (EU) 2019/770: bij levering gedurende een periode gaat alleen terug wat hoort bij de tijd met een gebrek en bij de tijd die nog zou komen. Die beperking staat niet in art. 7:50aj. -/
def richtlijn2019_770_terug (betaald perioden goed : Nat) : Nat := betaald * (perioden - goed) / perioden

/-- **Wie na tien goede maanden ontbindt, krijgt naar Nederlands recht het hele jaar terug, naar de richtlijn maar twee maanden.** Art. 7:50aj nam de uitzondering voor de goede periode niet over, en art. 7:50ao lid 3 zegt alleen dat voor de slechte periode niets is verschuldigd. -/
theorem art7_50aj_heleJaar : art7_50aj_terug 12000 = 12000 ∧ richtlijn2019_770_terug 12000 12 10 = 2000 ∧ richtlijn2019_770_terug 12000 12 0 = 12000 := by decide

/-- Art. 7:50aj lid 2: mag de handelaar inhoud van de consument (geen persoonsgegevens) na de ontbinding blijven gebruiken? Dezelfde vier uitzonderingen als in art. 6:230r lid 5. -/
@[artikel "7:50aj" 2]
def art7_50aj_magGebruiken (i : EigenInhoud) : Bool := i.magBlijvenGebruiken

/-- Art. 7:50aj lid 3: moet hij die inhoud op verzoek geven, kosteloos, binnen een redelijke termijn en in een gangbaar en machinaal leesbaar formaat? Behalve in de gevallen a, b en c van lid 2. -/
@[artikel "7:50aj" 3]
def art7_50aj_teruggeven (i : EigenInhoud) (gevraagd : Bool) : Bool := i.teruggeven gevraagd

/-- Art. 7:50aj lid 4 en 7:50ao lid 1: mag de consument na de ontbinding nog gebruiken of doorgeven? Nee, en de handelaar mag het beletten. -/
@[artikel "7:50aj" 4, artikel "7:50ao" 1]
def art7_50ao_magGebruiken (ontbonden : Bool) : Bool := art6_230s_lid7_magGebruiken ontbonden

/-- **Zeg je een fotodienst op omdat hij niet werkt, dan krijg je je foto's terug en moet de dienst ze wissen**; van een samen gemaakt album krijg je een kopie, maar het mag blijven staan. Gegevens over hoe je klikte, krijg je niet. -/
theorem art7_50aj_fotos : let u (i : EigenInhoud) := (art7_50aj_teruggeven i true, art7_50aj_magGebruiken i)
    [EigenInhoud.gewoon, .gezamenlijk, .gebruiksgegevens, .nutteloosErbuiten, .samengevoegd].map u = [(true, false), (true, true), (false, true), (false, true), (false, true)] ∧ art7_50aj_teruggeven .gewoon false = false ∧ art7_50ao_magGebruiken true = false ∧ art7_50ao_magGebruiken false = true := by decide

/-- Een terugbetaling door de handelaar (art. 7:50ak). -/
@[artikel "7:50ak" 1, artikel "7:50ak" 2, artikel "7:50ak" 3]
structure DigitaleTerugbetaling where
  /-- De dag waarop hij van de prijsvermindering of ontbinding hoorde. -/
  inKennis : Dag
  betaald : Option Dag
  zelfdeBetaalmiddel : Bool := true
  uitdrukkelijkIngestemd : Bool := false
  /-- De consument maakt door de terugbetaling extra kosten. -/
  kostenVoorConsument : Bool := false
  /-- Lid 3: de handelaar rekent een vergoeding voor het terugbetalen. -/
  vergoedingGerekend : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:50ak: is goed terugbetaald: in elk geval binnen veertien dagen, op een toegestane wijze (als in art. 6:230r lid 2) en zonder kosten? -/
@[artikel "7:50ak" 1, artikel "7:50ak" 2, artikel "7:50ak" 3]
def DigitaleTerugbetaling.voldoet (t : DigitaleTerugbetaling) : Bool :=
  t.betaald.any (· ≤ t.inKennis + 14) && art6_230r_lid2_betaalwijze t.zelfdeBetaalmiddel t.uitdrukkelijkIngestemd t.kostenVoorConsument && t.vergoedingGerekend == 0

/-- **Geld terug binnen twee weken, op dezelfde rekening en zonder administratiekosten.** Een tegoedbon mag alleen als de klant daar ja op zegt. -/
theorem art7_50ak_tegoedbon (d : Dag) : let t : DigitaleTerugbetaling := { inKennis := d, betaald := some (d + 14) }
    t.voldoet = true ∧ { t with betaald := some (d + 15) }.voldoet = false ∧ { t with betaald := none }.voldoet = false ∧ { t with zelfdeBetaalmiddel := false }.voldoet = false ∧ { t with zelfdeBetaalmiddel := false, uitdrukkelijkIngestemd := true }.voldoet = true ∧
    { t with kostenVoorConsument := true }.voldoet = false ∧ { t with vergoedingGerekend := 100 }.voldoet = false := by
  simp [DigitaleTerugbetaling.voldoet, art6_230r_lid2_betaalwijze]

/-- Art. 7:50ao lid 2: moet de consument de drager, zoals een spel op schijf, teruggeven? Op verzoek en op kosten van de handelaar, mits dat verzoek binnen veertien dagen kwam. Leeskeuze: "gerekend vanaf de dag" telt die dag zelf niet mee, zoals bij de terugbetaling. -/
@[artikel "7:50ao" 2]
def art7_50ao_dragerTerug (inKennis : Dag) (gevraagdOp : Option Dag) : Bool := gevraagdOp.any (· ≤ inKennis + 14)

/-- Art. 7:50ao lid 3: wat de consument moet betalen voor het gebruik in een periode vóór de ontbinding. Was het toen niet goed (`beantwoordde` is false), dan niets. Voor een goede periode geeft dit lid de handelaar zelf geen vordering; `volgensBoek6` is wat hij op een andere grond kan vragen.
Denkbaar is de waardevergoeding van art. 6:272, via art. 7:50ai lid 8. Of titel 1AA daarvan afwijkt, zegt de tekst niet; de bedragen gaan volgens art. 7:50aj hoe dan ook terug. -/
@[artikel "7:50ao" 3]
def art7_50ao_gebruiksvergoeding (beantwoordde : Bool) (volgensBoek6 : Nat) : Nat := if beantwoordde then volgensBoek6 else 0

/-- **Lid 3 sluit een vergoeding uit, maar maakt er geen**: over de slechte maanden kan de handelaar ook volgens art. 6:272 niets vragen, over de goede alleen wat Boek 6 hem geeft. Het betaalde krijgt de consument volledig terug (art. 7:50aj). -/
theorem art7_50ao_lid3_geenVordering (w b : Nat) : art7_50ao_gebruiksvergoeding false ((art6_272_waarde true true w w).getD 0) = 0 ∧ art7_50ao_gebruiksvergoeding true ((art6_272_waarde true true w w).getD 0) = w ∧ art7_50ao_gebruiksvergoeding true 0 = 0 ∧ art7_50aj_terug b = b := by
  simp [art7_50ao_gebruiksvergoeding, art6_272_waarde, art7_50aj_terug]

/-- **Vraagt de winkel pas na drie weken om de schijf, dan mag de klant hem houden.** Voor het spelen met een spel dat steeds vastliep, hoeft hij niets te betalen. -/
theorem art7_50ao_schijf (d w : Dag) : art7_50ao_dragerTerug d (some (d + 14)) = true ∧ art7_50ao_dragerTerug d (some (d + 15)) = false ∧ art7_50ao_dragerTerug d none = false ∧ art7_50ao_gebruiksvergoeding false w = 0 ∧ art7_50ao_gebruiksvergoeding true w = w := by
  simp [art7_50ao_dragerTerug, art7_50ao_gebruiksvergoeding]

/-! ## Tussentijds wijzigen (art. 7:50al) -/

/-- Een wijziging van iets digitaals dat gedurende een periode wordt geleverd, die verder gaat dan nodig is om het goed te houden (art. 7:50al). -/
@[artikel "7:50al" 1, artikel "7:50al" 2, artikel "7:50al" 4]
structure DigitaleWijziging where
  gedurendePeriode : Bool := true
  /-- Lid 1 a: het contract staat haar toe en geeft een gegronde reden. -/
  contractMetReden : Bool := true
  /-- b -/
  zonderKosten : Bool := true
  /-- c -/
  duidelijkGemeld : Bool := true
  /-- d: in de gevallen van lid 2 vooraf, binnen een redelijke termijn en op een duurzame drager gemeld: kenmerken, tijdstip en het recht om te ontbinden of ongewijzigd te houden. -/
  voorafOpDuurzameDrager : Bool := true
  /-- Lid 2: nadelig voor toegang of gebruik. -/
  nadelig : Bool := false
  gevolgenGering : Bool := false
  /-- Lid 4: de consument kon alles zonder extra kosten ongewijzigd houden, en dan blijft het aan de overeenkomst beantwoorden. -/
  ongewijzigdHoudenKan : Bool := false
  deriving DecidableEq, Repr

namespace DigitaleWijziging

/-- Art. 7:50al lid 2: is de wijziging meer dan gering nadelig? -/
@[artikel "7:50al" 2]
def lid2 (w : DigitaleWijziging) : Bool := w.nadelig && !w.gevolgenGering

/-- Art. 7:50al lid 1: mag de handelaar zo wijzigen? -/
@[artikel "7:50al" 1]
def toegestaan (w : DigitaleWijziging) : Bool := w.gedurendePeriode && w.contractMetReden && w.zonderKosten && w.duidelijkGemeld && (!w.lid2 || w.voorafOpDuurzameDrager)

/-- Art. 7:50al lid 2 en 4: kan de consument op dag `d` kosteloos ontbinden? Tot dertig dagen na de melding of, als dat later is, na de wijziging zelf. Leeskeuze: het kan vanaf de eerste van die twee dagen; daarvoor is er geen melding en geen wijziging om op af te gaan. -/
@[artikel "7:50al" 2, artikel "7:50al" 4]
def magOntbinden (w : DigitaleWijziging) (gemeld gewijzigd d : Dag) : Bool := w.lid2 && !w.ongewijzigdHoudenKan && decide (min gemeld gewijzigd ≤ d) && decide (d ≤ max gemeld gewijzigd + 30)

end DigitaleWijziging

/-- Art. 7:50ah lid 3 en 7:50al lid 3: welke artikelen de afwikkeling regelen na ontbinding wegens te late levering of een wijziging: dezelfde als bij een gebrek. -/
@[artikel "7:50ah" 3, artikel "7:50al" 3]
def digitaleAfwikkeling : List (String × Option Nat) := [("50ai", some 7), ("50aj", none), ("50ak", none), ("50ao", none)]

/-- **Haalt een streamingdienst de helft van de films weg, dan kan de klant binnen dertig dagen weg**, tenzij hij de oude versie mag houden. Een nieuwe kleur van de knoppen geeft geen recht. Zonder reden in het contract, of tegen extra kosten, mag de wijziging helemaal niet. -/
theorem art7_50al_films : let w : DigitaleWijziging := { nadelig := true }
    w.toegestaan = true ∧ w.magOntbinden 100 110 140 = true ∧ w.magOntbinden 100 110 141 = false ∧ w.magOntbinden 120 110 150 = true ∧ { w with ongewijzigdHoudenKan := true }.magOntbinden 100 110 111 = false ∧ { w with gevolgenGering := true }.magOntbinden 100 110 111 = false ∧ ({} : DigitaleWijziging).magOntbinden 100 110 111 = false ∧
    { w with voorafOpDuurzameDrager := false }.toegestaan = false ∧ ({ voorafOpDuurzameDrager := false } : DigitaleWijziging).toegestaan = true ∧ { w with contractMetReden := false }.toegestaan = false ∧ { w with zonderKosten := false }.toegestaan = false ∧ { w with duidelijkGemeld := false }.toegestaan = false ∧
    { w with gedurendePeriode := false }.toegestaan = false ∧ digitaleAfwikkeling.length = 4 ∧ digitaleAfwikkeling.contains ("50ai", some 7) = true := by decide

/-- **Weggaan om een wijziging kan pas als die is gemeld of doorgevoerd.** Gemeld op dag 100 en gewijzigd op dag 110: op dag 99 nog niet. Wijzigt de dienst stilletjes op dag 110 en meldt hij dat pas op dag 120, dan kan het vanaf dag 110. -/
theorem art7_50al_lid2_nietEerder : let w : DigitaleWijziging := { nadelig := true }
    [50, 99, 100, 140, 141].map (w.magOntbinden 100 110) = [false, false, true, true, false] ∧ [109, 110, 150, 151].map (w.magOntbinden 120 110) = [false, true, true, false] := by decide

/-! ## Verhaal, betalen en dwingend recht (art. 7:50am, 7:50an en 7:50ap) -/

/-- Art. 7:50am: gelden art. 7:24 en 7:25 overeenkomstig, zodat de handelaar op een eerdere schakel kan verhalen? Als niet leveren of een gebrek voortvloeit uit het doen of nalaten van iemand eerder in de keten. -/
@[artikel "7:50am"]
def art7_50am_verhaal (aansprakelijkJegensConsument doorEerdereSchakel : Bool) (k : Ketenverhaal) : Nat := if aansprakelijkJegensConsument && doorEerdereSchakel then k.bedrag else 0

/-- Art. 7:50am met art. 7:24: de schadevergoeding voor de consument, als niet leveren of een gebrek voortvloeit uit het doen of nalaten van iemand eerder in de keten. Art. 7:24 geldt dan overeenkomstig: productschade alleen als de handelaar het gebrek kende of behoorde te kennen, of beloofde dat het er niet was.
`none`: art. 7:50am wijst art. 7:24 niet aan; dan beslissen de gewone regels van Boek 6. -/
@[artikel "7:50am"]
def art7_50am_schade (aansprakelijkJegensConsument doorEerdereSchakel : Bool) (oorzaak : Oorzaak) (posten : List Koopschade) (kendeOfBehoordeTeKennen afwezigheidToegezegd : Bool) (eigenSchuld : EigenSchuld := {}) : Option Nat :=
  if aansprakelijkJegensConsument && doorEerdereSchakel then some (art7_24_vergoeding oorzaak posten kendeOfBehoordeTeKennen afwezigheidToegezegd eigenSchuld) else none

/-- **Wist de update van de ontwikkelaar de foto's van de klant, dan betaalt de appwinkel de schade en haalt hij haar bij de ontwikkelaar.** Brandt door dezelfde fout een bank af, dan is dat productschade: daarvoor betaalt de winkel alleen als hij het gebrek kende. -/
theorem art7_50am_update (k : Bool) : let foto : Koopschade := ⟨5000, none⟩; let bank : Koopschade := ⟨80000, some (.zaak false false false)⟩; let o : Oorzaak := { krachtensVerkeersopvatting := true }
    art7_50am_schade true true o [foto, bank] false false = some 5000 ∧ art7_50am_verhaal true true { schade := 5000 } = 5000 ∧ art7_50am_schade true true o [foto, bank] true false = some 85000 ∧ art7_50am_schade true true o [foto, bank] false true = some 85000 ∧
    art7_50am_schade true false o [foto] k k = none ∧ art7_50am_schade false true o [foto] k k = none := by cases k <;> decide

/-- Art. 7:50an: wat de consument moet betalen: de prijs of de digitale weergave van waarde, in centen. Persoonsgegevens zijn geen betaling. -/
@[artikel "7:50an"]
def DigitaleTegenprestatie.verschuldigd : DigitaleTegenprestatie → Nat
  | .prijs n | .weergaveVanWaarde n => n
  | _ => 0

/-- **De appwinkel kan de schade door een lek bij de ontwikkelaar halen, tenzij hij het lek kende.** Wie met gegevens betaalt, is geen geld schuldig. -/
theorem art7_50am_lek (n : Bool) (p : Nat) : art7_50am_verhaal true true { schade := 5000 } = 5000 ∧ art7_50am_verhaal true true { schade := 5000, verkoperKende := true } = 0 ∧ art7_50am_verhaal true false { schade := 5000 } = 0 ∧ art7_50am_verhaal false true { schade := 5000 } = 0 ∧
    (DigitaleTegenprestatie.persoonsgegevens n).verschuldigd = 0 ∧ (DigitaleTegenprestatie.prijs p).verschuldigd = p ∧ (DigitaleTegenprestatie.weergaveVanWaarde p).verschuldigd = p := ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- Art. 7:50ap lid 1: het gevolg van een beding ten nadele van de consument. `titelAnders`: de titel laat het zelf toe, zoals een ander leveringstijdstip. Anders dan bij koop zijn er geen artikelen waarvan vrij mag worden afgeweken. -/
@[artikel "7:50ap" 1]
def art7_50ap_beding (tenNadeleConsument titelAnders : Bool) : Geldigheid := halfdwingend tenNadeleConsument titelAnders

/-- Art. 7:50ap lid 2: verliest de consument zijn rechten door niet op tijd te klagen? Nee, want art. 6:89 geldt hier niet. `onderTitel`: de overeenkomst valt onder titel 1AA. -/
@[artikel "7:50ap" 2]
def art7_50ap_klachtOpTijd (onderTitel : Bool) (ontdekt : Option Dag) (hadMoetenOntdekken : Dag) (bekwameDagen : Nat) (protest : Option Dag) : Bool := onderTitel || art6_89_opTijdGeklaagd ontdekt hadMoetenOntdekken bekwameDagen protest

/-- **Bij een app hoef je niet snel te klagen, bij een bank wel.** Bij een gewone dienst vervalt het recht na de bekwame tijd (art. 6:89), en bij consumentenkoop blijft twee maanden veilig (art. 7:23); hier telt alleen de verjaring. "Alles vooruit, geen terugbetaling" is vernietigbaar. -/
theorem art7_50ap_laatKlagen (o : Option Dag) (h n : Nat) : art7_50ap_klachtOpTijd true o h n none = true ∧ art7_50ap_klachtOpTijd false o h n none = false ∧ ({ ontdekt := 100, bekwameDagen := 14, gemeld := none } : Koopklacht).tijdig = false ∧ art7_50ap_beding true false = .vernietigbaar ∧ art7_50ap_beding true true = .geldig ∧ art7_50ap_beding false false = .geldig :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
