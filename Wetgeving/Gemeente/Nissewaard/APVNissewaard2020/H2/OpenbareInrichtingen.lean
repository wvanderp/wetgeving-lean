import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Lokaal
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingstijden
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Termijnen
import Wetgeving.Rijk.UitvoeringsbesluitArt437.H01.Handelaren
import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving
import Wetgeving.Rijk.WetArbeidVreemdelingen.H01.Verbod
import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.VerklaringOmtrentGedrag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Rechten
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan

/-!
# Hoofdstuk 2, afdeling 4 — Toezicht op openbare inrichtingen (2:27–2:33)

Brontekst: `bron/tekst/H2.md`. De sluitingstijden (2:29, 2:30) staan in
`Sluitingstijden.lean`, met de definities van 2:27; hier de rest van de afdeling: 2:28, 2:28a–2:28i, 2:31, 2:32, 2:33.

Bewezen of vastgelegd:
* 2:28h onder g: de eis "ten minste drie maal verzocht" is overbodig naast "ten minste drie maal
  geweigerd" (`art2_28h_g_verzoeken_overbodig`);
* 2:28b lid 1 b en 2:28f lid 3 toetsen aan dezelfde eisen (2:28d);
* 2:28b lid 2 d verwijst naar een niet-bestaand "vijfde lid" en is geen weigeringsgrond;
* 2:31 b: personeel mag na sluitingstijd blijven, maar niet tijdens een sluiting op grond van
  2:30 (`art2_31_b_personeel_niet_bij_2_30`).
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020

/-! ## APV 2:28 Exploitatie openbare inrichting -/

/-- APV 2:28 lid 2: plaatsen waar geen vergunning nodig is. De APV omschrijft de plaatsen van b tot
en met e niet; dat iets een zorginstelling of museum is, is een feit. -/
@[artikel "2:28" 2]
inductive Art2_28_Locatie where
  /-- a: in een ruimte die misschien een winkel is. Of de activiteiten een nevenactiviteit van de
  winkelactiviteit vormen, is een feitelijke beoordeling. -/
  | winkel (ruimte : Wetgeving.Winkeltijdenwet.Ruimte) (nevenactiviteit : Bool)
  | zorginstelling | museum | bedrijfskantine | bedrijfsrestaurant
  | uitvaartcentrum | begraafplaats | crematorium
  | elders
  deriving DecidableEq, Repr

/-- APV 2:28 lid 2: vrijgesteld van de vergunningplicht. De Winkeltijdenwet beslist wat een winkel
is. -/
@[artikel "2:28" 2]
def art2_28_lid2_vrijgesteld : Art2_28_Locatie → Bool
  | .winkel r n => Wetgeving.Winkeltijdenwet.nevenactiviteitInWinkel r n
  | .elders => false
  | _ => true

/-- APV 2:29 lid 7 met 2:28 lid 2 onder a: de winkel waarvan de inrichting de sluitingstijden volgt,
als zij een nevenactiviteit van een winkel is. -/
def Art2_28_Locatie.winkelVan (l : Art2_28_Locatie) (w : Winkel) : Option Winkel :=
  match l with
  | .winkel r n => if Wetgeving.Winkeltijdenwet.nevenactiviteitInWinkel r n then some w else none
  | _ => none

/-- APV 2:28 lid 3: een besluit van de burgemeester dat categorieën inrichtingen vrijstelt. In CVDR
is zo'n besluit niet gevonden; daarom is het een parameter. -/
@[artikel "2:28" 3]
abbrev Art2_28_Lid3_Besluit := Art2_27_Ruimte → Bool

/-- APV 2:28 lid 1 (met lid 2 en 3): exploiteren zonder vergunning. -/
@[artikel "2:28" 1]
def art2_28_lid1_verboden (r : Art2_27_Ruimte) (l : Art2_28_Locatie)
    (lid3 : Option Art2_28_Lid3_Besluit) (vergunning : Bool) : Prop :=
  overtreding (art2_27_isOpenbareInrichting r = true)
    (vergunning ∨ art2_28_lid2_vrijgesteld l ∨ lid3.any (· r))

instance (r : Art2_27_Ruimte) (l : Art2_28_Locatie) (b : Option Art2_28_Lid3_Besluit) (v : Bool) :
    Decidable (art2_28_lid1_verboden r l b v) := by
  unfold art2_28_lid1_verboden; infer_instance

/-- De Winkeltijdenwet beslist: een koffiehoek als nevenactiviteit in een winkel heeft geen vergunning
nodig, in een showroom waar niet aan particulieren wordt verkocht wel. Is het café geen
nevenactiviteit, dan helpt de winkel niet. -/
example :
    let cafe := art2_27_voorbeeldCafe
    ¬ art2_28_lid1_verboden cafe (.winkel ⟨true, true, true⟩ true) none false ∧
    art2_28_lid1_verboden cafe (.winkel ⟨true, true, false⟩ true) none false ∧
    art2_28_lid1_verboden cafe (.winkel ⟨true, true, true⟩ false) none false := by decide

/-- APV 2:28 lid 4: geen positieve fictieve beschikking. -/
@[artikel "2:28" 4]
def art2_28_lid4_lexSilentioPositivo : Wetgeving.Dienstenwet.Regeling := .nietVanToepassing

/-! ## APV 2:28d Eisen aan exploitant en leidinggevenden -/

/-- Een persoon (exploitant of leidinggevende) met de feiten die 2:28d toetst. -/
@[artikel "2:28d"]
structure Art2_28d_Persoon where
  geboren : Datum
  /-- Onder b: "in enig opzicht van slecht levensgedrag" is een oordeel van de burgemeester. -/
  slechtLevensgedrag : Bool := false
  /-- Onder c: de curatelen die ooit over de persoon zijn uitgesproken. -/
  curatelen : List Wetgeving.BurgerlijkWetboek.Curatele := []
  deriving DecidableEq, Repr

/-- APV 2:28d: de persoon voldoet op datum `op` aan de eisen: achttien jaar bereikt, geen slecht
levensgedrag, niet onder curatele (art. 1:381 en 1:389 BW). -/
@[artikel "2:28d"]
def art2_28d_voldoet (p : Art2_28d_Persoon) (op : Datum) : Bool :=
  p.geboren.leeftijdBereikt op 18 && !p.slechtLevensgedrag &&
    !Wetgeving.BurgerlijkWetboek.staatOnderCuratele p.curatelen op.nr

/-- Op 9 februari 2024 voldoet wie op 9 februari 2006 is geboren, een dag later geboren niet. Een
opgeheven curatele telt niet meer. -/
example :
    let c (e : Option Dag) : Wetgeving.BurgerlijkWetboek.Curatele :=
      { uitgesproken := 100, vervangenOfOpgeheven := e }
    art2_28d_voldoet { geboren := ⟨2006, 2, 9⟩ } ⟨2024, 2, 9⟩ = true ∧
    art2_28d_voldoet { geboren := ⟨2006, 2, 10⟩ } ⟨2024, 2, 9⟩ = false ∧
    art2_28d_voldoet { geboren := ⟨1980, 1, 1⟩, curatelen := [c none] } ⟨2024, 2, 9⟩ = false ∧
    art2_28d_voldoet { geboren := ⟨1980, 1, 1⟩, curatelen := [c (some 200)] } ⟨2024, 2, 9⟩ = true := by
  decide +kernel

/-! ## APV 2:28a Indieningsvereisten -/

/-- Wat de aanvraag over één exploitant of leidinggevende bevat (2:28a lid 2 onder a, b, c en h). -/
@[artikel "2:28a"]
structure Art2_28a_Persoon where
  /-- a: de persoonsgegevens zijn vermeld. -/
  persoonsgegevens : Bool := true
  /-- a: het overgelegde identiteitsdocument. -/
  identiteitsdocument : Option Wetgeving.WetOpDeIdentificatieplicht.Document
  /-- De verblijfsfeiten; zij bepalen of b van toepassing is en of c klopt. -/
  verblijf : Wetgeving.Vreemdelingenwet2000.Verblijf := { status := .nederlander }
  /-- b: de verblijfstitel is overgelegd. -/
  verblijfstitelOvergelegd : Bool := false
  /-- c: het werk bij een werkgever; `none` als de persoon voor eigen rekening werkt. -/
  arbeid : Option Wetgeving.WetArbeidVreemdelingen.Arbeid := none
  /-- c: het verblijfsdocument laat een eigen onderneming toe. -/
  eigenOndernemingToegestaan : Bool := false
  /-- c: het bewijs is overgelegd. -/
  bewijsArbeidOvergelegd : Bool := true
  /-- h: de overgelegde verklaring omtrent het gedrag. -/
  vog : Option Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens.Verklaring
  deriving DecidableEq, Repr

/-- APV 2:28a lid 2 onder a: een geldig identiteitsbewijs (Wet op de identificatieplicht art. 1; de APV
noemt die wet hier niet, 3:6 wel). -/
def Art2_28a_Persoon.a (p : Art2_28a_Persoon) : Bool :=
  p.persoonsgegevens &&
    p.identiteitsdocument.any Wetgeving.WetOpDeIdentificatieplicht.art1_identiteitsbewijs

/-- Onder b: de verblijfstitel, als die volgens de Vreemdelingenwet 2000 van toepassing is. -/
def Art2_28a_Persoon.b (p : Art2_28a_Persoon) : Bool :=
  !Wetgeving.Vreemdelingenwet2000.verblijfstitelNodig p.verblijf || p.verblijfstitelOvergelegd

/-- Onder c: een bewijs dat de persoon in Nederland arbeid mag verrichten. Het bewijs moet kloppen:
de Wav en de Vreemdelingenwet 2000 beslissen. -/
def Art2_28a_Persoon.c (p : Art2_28a_Persoon) (dag : Dag) : Bool :=
  p.bewijsArbeidOvergelegd &&
    Wetgeving.WetArbeidVreemdelingen.gerechtigdTotArbeid p.verblijf dag p.arbeid
      p.eigenOndernemingToegestaan

/-- Onder h: een VOG, "opgesteld binnen drie maanden voorafgaand aan de aanvraag". -/
def Art2_28a_Persoon.h (p : Art2_28a_Persoon) (dag : Dag) : Bool :=
  p.vog.any (Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 3 · dag)

/-- **Zonder VOG is de aanvraag niet volledig**, wie de persoon ook is. -/
theorem Art2_28a_Persoon.h_zonderVog (p : Art2_28a_Persoon) (dag : Dag) (g : p.vog = none) : p.h dag = false := by
  simp [Art2_28a_Persoon.h, g]

/-- APV 2:28a lid 2: de gegevens in de aanvraag. Adressen zijn tekst. -/
@[artikel "2:28a" 2]
structure Art2_28a_Aanvraag where
  /-- De exploitant (bij een rechtspersoon: de bestuurders, 2:27 lid 3) en de leidinggevenden. -/
  personen : List Art2_28a_Persoon
  /-- d. -/
  inrichtingEnActiviteiten : Bool := true
  /-- e. -/
  adres : Option String
  telefoonnummer : Bool := true
  /-- f: het opgegeven nummer van inschrijving in het handelsregister. -/
  handelsregisternummer : Option Nat
  /-- g: het recht op de ruimte dat uit het overgelegde document blijkt. -/
  recht : Option Wetgeving.BurgerlijkWetboek.Recht
  /-- g: de ruimte (goederenrechtelijk). -/
  ruimte : Wetgeving.BurgerlijkWetboek.Object
  datum : Datum
  deriving DecidableEq, Repr

/-- Onder f: het nummer staat in het handelsregister bij een vestiging op het opgegeven adres. -/
def Art2_28a_Aanvraag.f (a : Art2_28a_Aanvraag)
    (register : List (Wetgeving.Handelsregisterwet2007.Inschrijving String)) : Bool :=
  match a.adres, a.handelsregisternummer with
  | some adres, some nummer =>
    Wetgeving.Handelsregisterwet2007.nummerVanVestigingOp register nummer adres a.datum.nr
  | _, _ => false

/-- Onder g: het recht geeft zeggenschap over de ruimte (eigendom, huur, erfpacht enzovoort). -/
def Art2_28a_Aanvraag.g (a : Art2_28a_Aanvraag) : Bool :=
  a.recht.any fun r => (Wetgeving.BurgerlijkWetboek.rechtsgrondVanZeggenschap r a.ruimte).isSome

/-- APV 2:28a lid 2: de aanvraag is volledig, gegeven het handelsregister. -/
@[artikel "2:28a" 2]
def art2_28a_lid2_volledig (register : List (Wetgeving.Handelsregisterwet2007.Inschrijving String))
    (a : Art2_28a_Aanvraag) : Bool :=
  !a.personen.isEmpty &&
    a.personen.all (fun p => p.a && p.b && p.c a.datum.nr && p.h a.datum.nr) &&
    a.inrichtingEnActiviteiten && a.adres.isSome && a.telefoonnummer && a.f register && a.g

/-- APV 2:28a leden 1–3: aanvraag door de exploitant op het vastgestelde formulier,
met alle toepasselijke gegevens en eventueel gevraagde aanvullingen. -/
@[artikel "2:28a"]
def art2_28a_nageleefd (register : List (Wetgeving.Handelsregisterwet2007.Inschrijving String))
    (a : Art2_28a_Aanvraag) (aanvrager : Art2_27_Betrokkene) (vastgesteldFormulier
    aanvullendeGegevensVerlangd aanvullendeGegevens : Prop) : Prop :=
  art2_27_lid3_exploitant aanvrager = true ∧ vastgesteldFormulier ∧ art2_28a_lid2_volledig register a ∧
    (aanvullendeGegevensVerlangd → aanvullendeGegevens)

/-- Een volledige aanvraag op 9 februari 2024 voor het café in het voorbeeldregister. -/
@[artikel "2:28a"]
def art2_28a_voorbeeld : Art2_28a_Aanvraag where
  personen := [{ identiteitsdocument := some (.identiteitskaart true)
                 vog := some ⟨.minister, true, true, (⟨2023, 11, 9⟩ : Datum).nr⟩ }]
  adres := some "Markt 1"
  handelsregisternummer := some 11
  recht := some .huur
  ruimte := Wetgeving.BurgerlijkWetboek.voorbeeldWoning
  datum := ⟨2024, 2, 9⟩

/-- Elke wet telt mee: de aanvraag is volledig, maar niet meer met een verlopen identiteitskaart, een
VOG van een dag te vroeg, een nummer zonder vestiging op het adres, een hypotheek in plaats van huur,
of een vreemdeling zonder verblijfstitel. -/
theorem art2_28a_lid2_elkStukTelt :
    let volledig := art2_28a_lid2_volledig Wetgeving.Handelsregisterwet2007.voorbeeldRegister
    let v := art2_28a_voorbeeld
    let vog (d : Datum) := some ⟨.minister, true, true, d.nr⟩
    let kaart := some (.identiteitskaart true)
    volledig v = true ∧
    volledig { v with personen := [⟨true, some (.identiteitskaart false), { status := .nederlander },
      false, none, false, true, vog ⟨2023, 11, 9⟩⟩] } = false ∧
    volledig { v with personen := [⟨true, kaart, { status := .nederlander },
      false, none, false, true, vog ⟨2023, 11, 8⟩⟩] } = false ∧
    volledig { v with handelsregisternummer := some 99 } = false ∧
    volledig { v with recht := some .hypotheek } = false ∧
    volledig { v with personen := [⟨true, kaart, { status := .andere },
      false, none, false, true, vog ⟨2023, 11, 9⟩⟩] } = false := by decide +kernel

/-! ## APV 2:28b Weigeringsgronden -/

/-- APV 2:28b lid 1 onder a: de exploitatie van een openbare inrichting is op die plaats in strijd met
het omgevingsplan. Het plan per perceel (`d`) is wat het Omgevingsloket voor die locatie toont. -/
@[artikel "2:28b" 1]
def art2_28b_lid1a_strijdOmgevingsplan {L : Type} (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel L)
    (op : Datum) (plaats : L) (a : Wetgeving.OmgevingsplanNissewaard.Activiteit) : Bool :=
  Wetgeving.OmgevingsplanNissewaard.strijdMetOmgevingsplan d op.nr plaats
    { a with gebruik := .openbareInrichting }

/-- APV 2:28b lid 1: de burgemeester **moet** weigeren. -/
@[artikel "2:28b" 1]
def art2_28b_lid1_moetWeigeren {L : Type} (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel L)
    (op : Datum) (plaats : L) (a : Wetgeving.OmgevingsplanNissewaard.Activiteit)
    (personen : List Art2_28d_Persoon) : Bool :=
  art2_28b_lid1a_strijdOmgevingsplan d op plaats a || personen.any (fun p => !art2_28d_voldoet p op)

/-- Het plan beslist. Op perceel 1 laat een (verzonnen) bestemmingsplan alleen kantoren toe, op
perceel 2 geldt dat plan niet: de vergunning moet op 1 worden geweigerd en op 2 niet. -/
example :
    let d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Nat := { besluiten := [
      { figuur := .bestemmingsplan, inwerkingtreding := 0
        regels := [{ bron := "voorbeeld", geldtOp := (· == 1)
                     werking := .functie fun a => a.gebruik == .ander }] }] }
    let a : Wetgeving.OmgevingsplanNissewaard.Activiteit :=
      { gebruik := .openbareInrichting, feiten := { plaats := .bouwwerk } }
    let p : Art2_28d_Persoon := { geboren := ⟨1980, 1, 1⟩ }
    art2_28b_lid1_moetWeigeren d voorbeelddag 1 a [p] = true ∧
    art2_28b_lid1_moetWeigeren d voorbeelddag 2 a [p] = false := by decide +kernel

/-- APV 2:28b lid 2 onder c: iemand die in de inrichting werkt, met de feiten zoals die uit de
aanwijzingen blijken. Of er zulke "aanwijzingen" zijn, blijft een waardering van bewijs. -/
@[artikel "2:28b" 2]
structure Art2_28b_Werkende where
  verblijf : Wetgeving.Vreemdelingenwet2000.Verblijf
  arbeid : Wetgeving.WetArbeidVreemdelingen.Arbeid := {}
  /-- Werkt buiten de beperking van de verblijfsvergunning (Vw 2000 art. 14 lid 3). -/
  arbeidBuitenBeperking : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:28b lid 2 onder c: iemand werkt er op dag `dag` in strijd met de Wet arbeid vreemdelingen of
de Vreemdelingenwet 2000. -/
@[artikel "2:28b" 2]
def art2_28b_lid2c_illegaleArbeid (werkenden : List Art2_28b_Werkende) (dag : Dag) : Bool :=
  werkenden.any fun w =>
    Wetgeving.WetArbeidVreemdelingen.werktInStrijdMetWavOfVw w.verblijf dag w.arbeid
      w.arbeidBuitenBeperking

/-- De wetten beslissen: een vreemdeling met rechtmatig verblijf werkt zonder
tewerkstellingsvergunning in strijd met de Wav, met vergunning niet; een Nederlander nooit. -/
example :
    let v : Wetgeving.Vreemdelingenwet2000.Verblijf :=
      { status := .andere, vergunningen := [⟨.regulierBepaald .studie, 0, none⟩] }
    art2_28b_lid2c_illegaleArbeid [{ verblijf := v }] voorbeelddag.nr = true ∧
    art2_28b_lid2c_illegaleArbeid [{ verblijf := v, arbeid := { vergunning := true } }]
      voorbeelddag.nr = false ∧
    art2_28b_lid2c_illegaleArbeid [{ verblijf := { status := .nederlander } }] voorbeelddag.nr = false :=
  by decide +kernel

/-- APV 2:28b lid 2 onder e: een eerdere sluiting van een inrichting. -/
@[artikel "2:28b" 2]
inductive Art2_28b_Sluiting where
  /-- Gesloten wegens (ernstige vrees voor) verstoring van de openbare orde of aantasting van het
  woon- of leefklimaat, van `van` tot (niet met) `tot`. Welk besluit dat was (bijvoorbeeld APV 2:30 of
  2:38, of art. 174 Gemeentewet) maakt niet uit. -/
  | ordeOfLeefklimaat (van : Dag) (tot : Option Dag)
  /-- Gesloten op grond van art. 13b Opiumwet. -/
  | opiumwet (b : Wetgeving.Opiumwet.Sluitingsbesluit)
  deriving DecidableEq, Repr

/-- De inrichting is in de periode van `begin` tot (niet met) `eind` gesloten geweest. -/
def Art2_28b_Sluiting.inPeriode (begin eind : Dag) : Art2_28b_Sluiting → Bool
  | .ordeOfLeefklimaat van tot =>
    decide (van < eind) && tot.all fun t => decide (begin < t ∧ van < t)
  | .opiumwet b => b.geslotenGeweest begin eind

/-- Een inrichting die de exploitant of leidinggevende eerder exploiteerde. -/
@[artikel "2:28b"]
structure Art2_28b_EerdereExploitatie where
  van : Dag
  /-- Eerste dag na de exploitatie; `none` als zij nog loopt. -/
  tot : Option Dag := none
  sluitingen : List Art2_28b_Sluiting := []
  deriving DecidableEq, Repr

/-- De eerste dag van de drie jaar voor de aanvraag. Bij een aanvraag op 29 februari is dat
28 februari. -/
@[artikel "2:28b" 2]
def art2_28b_lid2e_beginDrieJaar (aanvraag : Datum) : Dag :=
  let j := aanvraag.jaar - 3
  (⟨j, aanvraag.maand, min aanvraag.dag (Wetgeving.Kalender.maandLengte j aanvraag.maand)⟩ : Datum).nr

/-- APV 2:28b lid 2 onder e. **Interpretatie:** "binnen drie jaar voor de aanvraag" geldt zowel voor
de exploitatie als voor de sluiting. Letterlijk hoort de termijn alleen bij "geëxploiteerd"; dan zou
ook een sluiting van lang geleden, onder een andere exploitant, meetellen. -/
@[artikel "2:28b" 2]
def art2_28b_lid2e_eerdereSluiting (eerder : List Art2_28b_EerdereExploitatie) (aanvraag : Datum) :
    Bool :=
  let begin := art2_28b_lid2e_beginDrieJaar aanvraag
  eerder.any fun e =>
    decide (e.van < aanvraag.nr) && e.tot.all (fun t => decide (begin < t)) &&
      e.sluitingen.any (·.inPeriode begin aanvraag.nr)

/-- Bij een aanvraag op 9 februari 2024 telt een 13b-sluiting mee die op 10 februari 2021 eindigde
(laatste dag 9 februari 2021), maar niet een die een dag eerder eindigde, en ook niet een vernietigde.
Met drie keer 365 dagen zou de grens door 29 februari 2024 en andere schrikkeldagen verschuiven. -/
example :
    let e (tot : Datum) (vervallen : Bool) : List Art2_28b_EerdereExploitatie :=
      [{ van := 0, sluitingen := [.opiumwet
          { feiten := { pand := .lokaal true }, vanaf := (⟨2020, 11, 10⟩ : Datum).nr, tot := some tot.nr,
            vervallen }] }]
    art2_28b_lid2e_eerdereSluiting (e ⟨2021, 2, 10⟩ false) ⟨2024, 2, 9⟩ = true ∧
    art2_28b_lid2e_eerdereSluiting (e ⟨2021, 2, 9⟩ false) ⟨2024, 2, 9⟩ = false ∧
    art2_28b_lid2e_eerdereSluiting (e ⟨2021, 2, 10⟩ true) ⟨2024, 2, 9⟩ = false := by decide +kernel

/-- APV 2:28b lid 2: de facultatieve weigeringsgronden, naast 1:8. Onderdeel a (met d als
afwegingskader) en b zijn oordelen van de burgemeester; c en e volgen uit de feiten. -/
@[artikel "2:28b" 2]
def art2_28b_lid2_kanWeigeren (gevaarOrdeOfWoonLeefklimaat verwachteAfwijkingAanvraag : Prop)
    (werkenden : List Art2_28b_Werkende) (eerder : List Art2_28b_EerdereExploitatie)
    (aanvraag : Datum) : Prop :=
  gevaarOrdeOfWoonLeefklimaat ∨ verwachteAfwijkingAanvraag ∨
    art2_28b_lid2c_illegaleArbeid werkenden aanvraag.nr = true ∨
    art2_28b_lid2e_eerdereSluiting eerder aanvraag = true

/-! ## APV 2:28c Inhoud exploitatievergunning -/

/-- APV 2:28c lid 1 onder b–d: de omschrijving van de inrichting in de vergunning. -/
@[artikel "2:28c" 1]
structure Art2_28c_Omschrijving where
  bedrijfsuitoefening : String
  plaats : String
  /-- d: situering en oppervlakte van terrassen (m²). -/
  terrassen : List (String × Nat) := []
  deriving DecidableEq, Repr

/-- APV 2:28c lid 1 en 2: wat in de vergunning en het aanhangsel staat. -/
@[artikel "2:28c"]
structure Art2_28c_Vergunning extends Art2_28c_Omschrijving where
  vergunninghouder : String
  voorschriften : List String := []
  /-- Lid 2: het aanhangsel met de leidinggevenden. -/
  aanhangsel : List String := []
  deriving DecidableEq, Repr

/-- Deze persoon staat op de vergunning of het aanhangsel. -/
def Art2_28c_Vergunning.vermeldt (v : Art2_28c_Vergunning) (naam : String) : Bool :=
  naam == v.vergunninghouder || v.aanhangsel.contains naam

/-- APV 2:28c lid 3: vergunning en aanhangsel (of afschriften) zijn in de inrichting aanwezig. -/
@[artikel "2:28c" 3]
def art2_28c_lid3_nageleefd (vergunningAanwezig aanhangselAanwezig : Bool) : Bool :=
  vergunningAanwezig && aanhangselAanwezig

/-! ## APV 2:28e / 2:28f Aanwezigheid en bijschrijving leidinggevende -/

/-- De status van een verzoek om bijschrijving (2:28f). -/
@[artikel "2:28f"]
structure Art2_28f_Verzoek where
  /-- De persoon om wiens bijschrijving is verzocht. -/
  persoon : String
  /-- Lid 2: de ontvangst is bevestigd. -/
  ontvangstBevestigd : Bool
  /-- Er is al op het verzoek beslist. -/
  beslist : Bool
  deriving DecidableEq, Repr

/-- APV 2:28f leden 1–2: melding door exploitant en onverwijlde schriftelijke of
elektronische ontvangstbevestiging door de burgemeester. -/
@[artikel "2:28f" 2]
def art2_28f_lid2_nageleefd (exploitantHeeftGemeld onverwijld schriftelijk elektronisch : Prop) : Prop :=
  exploitantHeeftGemeld → onverwijld ∧ (schriftelijk ∨ elektronisch)

/-- APV 2:28e: geopend voor publiek zonder dat (a) een op de vergunning of het aanhangsel vermelde
exploitant of leidinggevende aanwezig is, of (b) een persoon wiens bijschrijving is gevraagd, terwijl
de ontvangst is bevestigd en nog niet is beslist. `vergunning`: de verleende vergunning, als die er
is; `aanwezigen`: wie er is. -/
@[artikel "2:28e"]
def art2_28e_verboden (ruimte : Art2_27_Ruimte) (geopend : Bool) (vergunning : Option Art2_28c_Vergunning)
    (aanwezigen : List String) (verzoeken : List Art2_28f_Verzoek) : Prop :=
  overtreding (art2_27_isOpenbareInrichting ruimte = true ∧ geopend = true)
    (aanwezigen.any (fun n => vergunning.any (·.vermeldt n)) = true ∨
      verzoeken.any (fun v =>
        aanwezigen.contains v.persoon && v.ontvangstBevestigd && !v.beslist) = true)

instance (r : Art2_27_Ruimte) (g : Bool) (v : Option Art2_28c_Vergunning) (a : List String)
    (l : List Art2_28f_Verzoek) : Decidable (art2_28e_verboden r g v a l) := by
  unfold art2_28e_verboden; infer_instance

/-- De vergunning (2:28c) en het verzoek (2:28f) beslissen: met leidinggevende B van het aanhangsel
mag de zaak open, met C alleen zolang op diens verzoek nog niet is beslist. -/
example :
    let v : Art2_28c_Vergunning :=
      { bedrijfsuitoefening := "café", plaats := "Markt 1", vergunninghouder := "A",
        aanhangsel := ["B"] }
    ¬ art2_28e_verboden art2_27_voorbeeldCafe true (some v) ["B"] [] ∧ art2_28e_verboden art2_27_voorbeeldCafe true (some v) ["C"] [] ∧
    ¬ art2_28e_verboden art2_27_voorbeeldCafe true (some v) ["C"] [⟨"C", true, false⟩] ∧
    art2_28e_verboden art2_27_voorbeeldCafe true (some v) ["C"] [⟨"C", true, true⟩] := by decide

/-- **Bevinding.** 2:28e maakt geen uitzondering voor een inrichting die volgens 2:28 lid 2 of 3 geen
vergunning nodig heeft. Letterlijk mag die nooit open: er is geen vergunning waarop iemand staat. -/
theorem art2_28e_vergunningvrij (r : Art2_27_Ruimte) (h : art2_27_isOpenbareInrichting r = true)
    (aanwezigen : List String) : art2_28e_verboden r true none aanwezigen [] := by
  simp [art2_28e_verboden, overtreding, h]

/-- APV 2:28f lid 3: de burgemeester weigert de bijschrijving als de persoon niet aan 2:28d
voldoet (en, gelezen als "alleen dan", verleent haar anders). -/
@[artikel "2:28f" 3]
def art2_28f_lid3_weigeren (p : Art2_28d_Persoon) (op : Datum) : Bool := !art2_28d_voldoet p op

/-- 2:28b lid 1 b en 2:28f lid 3 zijn consistent: een persoon die bij bijschrijving geweigerd
moet worden, zou bij de vergunningaanvraag ook tot een verplichte weigering hebben geleid. -/
theorem art2_28f_consistent_met_2_28b {L : Type} (p : Art2_28d_Persoon)
    (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel L) (op : Datum) (plaats : L)
    (a : Wetgeving.OmgevingsplanNissewaard.Activiteit) :
    art2_28f_lid3_weigeren p op = true → art2_28b_lid1_moetWeigeren d op plaats a [p] = true := by
  simp only [art2_28f_lid3_weigeren, art2_28b_lid1_moetWeigeren, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true]
  exact Or.inr

/-! ## APV 2:28g Wijziging exploitatievergunning -/

/-- APV 2:28g lid 1: een wijziging moet "binnen één maand" gemeld worden: een kalendermaand, met de
Algemene termijnenwet. -/
@[artikel "2:28g" 1]
def art2_28g_lid1_tijdigGemeld (wijziging melding : Dag) : Bool :=
  binnenTermijn wijziging melding (.maanden 1)

/-- Een wijziging van 31 januari 2024 moet uiterlijk op 29 februari zijn gemeld; een wijziging van
9 februari niet op zaterdag 9 maart, maar uiterlijk op maandag 11 maart. -/
example :
    let tijdig (a b : Datum) := art2_28g_lid1_tijdigGemeld a.nr b.nr
    tijdig ⟨2024, 1, 31⟩ ⟨2024, 2, 29⟩ = true ∧ tijdig ⟨2024, 1, 31⟩ ⟨2024, 3, 1⟩ = false ∧
    tijdig ⟨2024, 2, 9⟩ ⟨2024, 3, 11⟩ = true ∧ tijdig ⟨2024, 2, 9⟩ ⟨2024, 3, 12⟩ = false := by
  decide +kernel

/-- APV 2:28g lid 1: is de inrichting (`werkelijk`) niet langer in overeenstemming met de omschrijving
in de vergunning (2:28c lid 1), dan moet dat worden gemeld. -/
@[artikel "2:28g" 1]
def art2_28g_lid1_nageleefd (vergund werkelijk : Art2_28c_Omschrijving)
    (wijziging : Dag) (meldingAanBurgemeester : Option Dag) : Prop :=
  werkelijk ≠ vergund → meldingAanBurgemeester.any (art2_28g_lid1_tijdigGemeld wijziging) = true

instance (v w : Art2_28c_Omschrijving) (d : Dag) (m : Option Dag) :
    Decidable (art2_28g_lid1_nageleefd v w d m) := by
  unfold art2_28g_lid1_nageleefd; infer_instance

/-- APV 2:28g lid 2: bij een wijziging verstrekt de burgemeester een gewijzigde vergunning als aan de
gestelde eisen is voldaan. Dat zijn in dit model de eisen waarbij een nieuwe vergunning moet worden
geweigerd (2:28b lid 1): het omgevingsplan en, voor exploitant en leidinggevenden, 2:28d. -/
@[artikel "2:28g" 2]
def art2_28g_lid2_moetVerstrekken {L : Type} (vergund werkelijk : Art2_28c_Omschrijving)
    (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel L) (op : Datum) (plaats : L)
    (a : Wetgeving.OmgevingsplanNissewaard.Activiteit) (personen : List Art2_28d_Persoon) : Prop :=
  werkelijk ≠ vergund ∧ art2_28b_lid1_moetWeigeren d op plaats a personen = false

/-- 2:28d beslist: met een leidinggevende van zeventien hoeft de gewijzigde vergunning niet te worden
verstrekt. -/
theorem art2_28g_lid2_volgt_2_28d {L : Type} (v w : Art2_28c_Omschrijving)
    (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel L) (op : Datum) (plaats : L)
    (a : Wetgeving.OmgevingsplanNissewaard.Activiteit) (ps : List Art2_28d_Persoon)
    (p : Art2_28d_Persoon) (hp : p ∈ ps) (h : art2_28d_voldoet p op = false) :
    ¬ art2_28g_lid2_moetVerstrekken v w d op plaats a ps := by
  rintro ⟨_, hw⟩
  simp only [art2_28b_lid1_moetWeigeren, Bool.or_eq_false_iff, List.any_eq_false] at hw
  exact hw.2 p hp (by simp [h])

/-- Een groter terras vraagt een gewijzigde vergunning; die volgt als er geen plan in de weg staat en
de exploitant meerderjarig is, en niet als hij zeventien is. -/
example :
    let vergund : Art2_28c_Omschrijving := ⟨"café", "Markt 1", [("voorzijde", 20)]⟩
    let a : Wetgeving.OmgevingsplanNissewaard.Activiteit :=
      { gebruik := .openbareInrichting, feiten := { plaats := .bouwwerk } }
    let verstrekken (geboren : Datum) := art2_28g_lid2_moetVerstrekken vergund
      { vergund with terrassen := [("voorzijde", 30)] }
      ({} : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Unit) ⟨2024, 2, 9⟩ () a [{ geboren }]
    verstrekken ⟨1980, 1, 1⟩ ∧ ¬ verstrekken ⟨2006, 6, 1⟩ :=
  ⟨⟨by decide, by decide +kernel⟩, fun h => absurd h.2 (by decide +kernel)⟩

/-! ## APV 2:28h Intrekkings-, wijzigings- en schorsingsgronden -/

/-- Een verzoek om bijschrijving (2:28f lid 1) en het besluit daarop. -/
@[artikel "2:28h"]
structure Art2_28h_Verzoek where
  dag : Dag
  /-- De burgemeester heeft het geweigerd op grond van 2:28f lid 3. Dat is een genomen besluit, dus een
  feit; of het terecht was, volgt uit `art2_28f_lid3_weigeren`. -/
  geweigerd : Bool
  deriving DecidableEq, Repr

/-- Verzoeken in de periode van twee kalenderjaren tot en met dag `t`. -/
@[artikel "2:28h"]
def art2_28h_inPeriode (t : Dag) (v : Art2_28h_Verzoek) : Bool :=
  v.dag ≤ t && t < Wetgeving.Kalender.jarenLater v.dag 2

/-- APV 2:28h onder g: in een periode van twee jaar ten minste drie verzoeken **en** ten
minste drie weigeringen. -/
@[artikel "2:28h"]
def art2_28h_g (vs : List Art2_28h_Verzoek) (t : Dag) : Bool :=
  3 ≤ (vs.filter (art2_28h_inPeriode t)).length &&
  3 ≤ ((vs.filter (art2_28h_inPeriode t)).filter (·.geweigerd)).length

/-- **2:28h onder g, eerste helft is overbodig**: drie weigeringen in de periode zijn ook
drie verzoeken in de periode. De voorwaarde is dus gewoon "ten minste drie weigeringen". -/
theorem art2_28h_g_verzoeken_overbodig (vs : List Art2_28h_Verzoek) (t : Dag) :
    art2_28h_g vs t = decide (3 ≤ ((vs.filter (art2_28h_inPeriode t)).filter (·.geweigerd)).length) := by
  unfold art2_28h_g
  have h := List.length_filter_le (·.geweigerd) (vs.filter (art2_28h_inPeriode t))
  by_cases h3 : 3 ≤ ((vs.filter (art2_28h_inPeriode t)).filter (·.geweigerd)).length
  · have : 3 ≤ (vs.filter (art2_28h_inPeriode t)).length := Nat.le_trans h3 h
    rw [decide_eq_true this]
    rfl
  · rw [decide_eq_false h3]
    cases decide (3 ≤ (vs.filter (art2_28h_inPeriode t)).length) <;> rfl

/-- Onder b koppelt aan 2:28d. -/
@[artikel "2:28h"]
def art2_28h_b (personen : List Art2_28d_Persoon) (op : Datum) : Bool :=
  personen.any (fun p => !art2_28d_voldoet p op)

/-! ## APV 2:33 Wie bevoegd is, voor 2:28i en onderaan dit bestand -/

/-- De artikelen die 2:33 noemt: "artikel 2:28 tot en met 2:30". We lezen dat inclusief
2:28a–2:28i (die tussen 2:28 en 2:29 staan). -/
@[artikel "2:33"]
inductive Art2_33_Artikel where
  | a2_28 | a2_28a | a2_28b | a2_28c | a2_28d | a2_28e | a2_28f | a2_28g | a2_28h | a2_28i
  | a2_29 | a2_30
  /-- Elk ander artikel. -/
  | ander
  deriving DecidableEq, Repr

/-- APV 2:33: wie is bevoegd? Het college als de inrichting geen publiek gebouw of erf in de
zin van art. 174 Gemeentewet is (en het artikel in de reeks 2:28–2:30 valt), anders de
burgemeester (zoals in die artikelen zelf staat). -/
@[artikel "2:33"]
def art2_33_bevoegd (o : Wetgeving.Gemeentewet.Art174_Object) (a : Art2_33_Artikel) :
    Bestuursorgaan :=
  if !Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o && a != .ander then .college
  else .burgemeester

/-! ## APV 2:28i Beëindiging en overgang exploitatie -/

/-- APV 2:28i lid 1: melding van beëindiging "binnen twee weken". -/
@[artikel "2:28i" 1]
def art2_28i_lid1_tijdig (beeindiging melding : Dag) : Bool :=
  binnenTermijn beeindiging melding (.weken 2)

/-- De melding van 2:28i lid 1. -/
@[artikel "2:28i" 1]
structure Art2_28i_Melding where
  dag : Dag
  schriftelijk : Bool := true
  ontvanger : Bestuursorgaan := .burgemeester
  deriving DecidableEq, Repr

/-- APV 2:28i lid 1: de beëindiging is binnen twee weken schriftelijk gemeld aan de burgemeester, of aan het
college als 2:33 het college aanwijst. -/
@[artikel "2:28i" 1]
def art2_28i_lid1_nageleefd (o : Wetgeving.Gemeentewet.Art174_Object) (beeindiging : Dag)
    (melding : Option Art2_28i_Melding) : Bool :=
  melding.any fun m => art2_28i_lid1_tijdig beeindiging m.dag && m.schriftelijk &&
    m.ontvanger == art2_33_bevoegd o .a2_28i

/-- De melding na vrijdag 9 februari 2024 kan tot en met vrijdag 23 februari, alleen schriftelijk. Van een
café hoort zij bij de burgemeester, van een inrichting die geen publiek gebouw is bij het college (2:33). -/
theorem art2_28i_lid1_melding :
    let cafe : Wetgeving.Gemeentewet.Art174_Object := { voorPubliekOpenstaandGebouw := true }
    let dicht := (⟨2024, 2, 9⟩ : Datum).nr
    let m : Art2_28i_Melding := { dag := dicht + 14 }
    art2_28i_lid1_nageleefd cafe dicht (some m) = true ∧
    art2_28i_lid1_nageleefd cafe dicht none = false ∧
    art2_28i_lid1_nageleefd cafe dicht (some { m with dag := dicht + 15 }) = false ∧
    art2_28i_lid1_nageleefd cafe dicht (some { m with schriftelijk := false }) = false ∧
    art2_28i_lid1_nageleefd cafe dicht (some { m with ontvanger := .college }) = false ∧
    art2_28i_lid1_nageleefd {} dicht (some { m with ontvanger := .college }) = true := by
  decide +kernel

/-- APV 2:28i lid 2: de toestemming tot voortzetting geldt totdat op de aanvraag is beslist. -/
@[artikel "2:28i" 2]
def art2_28i_lid2_toestemmingGeldt (toestemming : Bool) (beslisdag : Option Dag) (t : Dag) : Bool :=
  toestemming && match beslisdag with
    | none => true
    | some b => t < b

/-- APV 2:28i lid 2: voortzetting na aanvraag bij ongewijzigde overname. -/
@[artikel "2:28i" 2]
def art2_28i_lid2_kanToestaan (ongewijzigdeOvername verzoekRechtsopvolger aanvraagIngediend : Prop) :
    Prop :=
  ongewijzigdeOvername ∧ verzoekRechtsopvolger ∧ aanvraagIngediend

/-! ## APV 2:31 Verboden gedragingen -/

/-- De gedragingen van 2:31. -/
@[artikel "2:31"]
inductive Art2_31_Gedraging where
  /-- a: de orde verstoren. -/
  | ordeVerstoren
  /-- b: zich in de inrichting bevinden. -/
  | aanwezig
  /-- c: op het terras verstrekken aan wie het terras niet gebruikt. -/
  | terrasVerstrekkingAanNietGebruikers
  /-- d: dienst doen in kennelijke staat van dronkenschap of onder invloed. -/
  | dienstOnderInvloed
  deriving DecidableEq, Repr

/-- APV 2:31 onder b: zich in de inrichting bevinden (1) na sluitingstijd, tenzij personeel,
of (2) tijdens een sluiting krachtens een besluit van 2:30 lid 1. Grammaticaal hoort "tenzij het
personeel betreft" alleen bij (1). Een ontheffing (2:29 lid 3) of een verruimend besluit (2:30)
verschuift de sluitingstijd. -/
@[artikel "2:31"]
def art2_31_b_verboden (i : Art2_29_Inrichting) (personeel : Bool) (t : Moment) : Prop :=
  (art2_30_gesloten i t ∧ personeel = false) ∨ art2_30_bepaalt i.besluit i.opium t = some true

instance (i : Art2_29_Inrichting) (p : Bool) (t : Moment) : Decidable (art2_31_b_verboden i p t) := by
  unfold art2_31_b_verboden; infer_instance

/-- **Gevolg van de letterlijke tekst:** personeel dat aanwezig is tijdens een sluiting op
grond van 2:30 overtreedt 2:31 b; na de gewone sluitingstijd (2:29) niet. -/
theorem art2_31_b_personeel_niet_bij_2_30 (i : Art2_29_Inrichting) (p : Periode) (t t' : Moment)
    (ho : i.opium = none) (hp : p.bevat t = true) :
    art2_31_b_verboden { i with besluit := some (.sluiting p) } true t ∧
    ¬ art2_31_b_verboden { i with besluit := none } true t' := by
  constructor
  · right; simp [art2_30_bepaalt, art2_30_lid2_opiumwetVoorziet, Art2_30_Besluit.bepaalt, hp, ho]
  · simp [art2_31_b_verboden, art2_30_bepaalt]

/-- Bezoekers (geen personeel) mogen na sluitingstijd (2:29 lid 1 en 7) niet in de inrichting zijn. -/
theorem art2_31_b_bezoeker_na_sluitingstijd (i : Art2_29_Inrichting) (t : Moment)
    (hb : i.besluit = none) (ho : i.ontheffing = none) (h : art2_29_lid7_gesloten i.winkel t) :
    art2_31_b_verboden i false t :=
  Or.inl ⟨(art2_30_zonder_besluit i t hb ho).mpr h, rfl⟩

/-- 2:29 lid 3 beslist mee: met een ontheffing tot 02.00 uur mag een bezoeker vrijdag om 01.30 uur
binnen zijn, zonder niet. -/
example :
    let i : Art2_29_Inrichting := { ruimte := art2_27_voorbeeldCafe }
    let o : Ontheffing := ⟨.inPeilweek .vrijdag 1 0, .inPeilweek .vrijdag 2 0⟩
    art2_31_b_verboden i false (.inPeilweek .vrijdag 1 30) ∧
    ¬ art2_31_b_verboden { i with ontheffing := some o } false (.inPeilweek .vrijdag 1 30) := by
  decide +kernel

/-- APV 2:31 onderdelen a–d: wanneer de gedraging verboden is. Of de ruimte een openbare
inrichting is, volgt uit 2:27. -/
@[artikel "2:31"]
def art2_31_verboden (i : Art2_29_Inrichting) (g : Art2_31_Gedraging) (personeel : Bool)
    (t : Moment) : Prop :=
  art2_27_isOpenbareInrichting i.ruimte = true ∧
    (g = .aanwezig → art2_31_b_verboden i personeel t)

/-- 2:27 beslist: orde verstoren in een café is verboden op grond van 2:31, in een ruimte die geen
openbare inrichting is niet. -/
example (t : Moment) :
    art2_31_verboden { ruimte := art2_27_voorbeeldCafe } .ordeVerstoren false t ∧
    ¬ art2_31_verboden { ruimte := { bedrijfsmatig := false } } .ordeVerstoren false t :=
  ⟨⟨by decide, nofun⟩, fun h => absurd h.1 (by decide)⟩

/-! ## APV 2:32 Handel binnen openbare inrichtingen -/

/-- De feiten over handel in een inrichting. `dader` verricht de transactie. -/
@[artikel "2:32"]
structure Art2_32_Handel where
  dader : Wetgeving.UitvoeringsbesluitArt437.Handelaar
  /-- De handelaar voor wie de dader optreedt. -/
  namens : Option Wetgeving.UitvoeringsbesluitArt437.Handelaar := none
  /-- In de inrichting wordt een voorwerp verworven, verkocht of overgedragen. -/
  transactie : Bool := true
  /-- Wie dat toestaat. -/
  toegestaanDoor : List Art2_27_Betrokkene
  deriving DecidableEq, Repr

/-- APV 2:32: de exploitant laat toe dat een handelaar, aangewezen in het Uitvoeringsbesluit ex
artikel 437, eerste lid, Sr, of een voor hem handelend persoon (art. 437 lid 2 Sr), in de openbare
inrichting goederen verwerft, verkoopt of overdraagt. -/
@[artikel "2:32"]
def art2_32_overtreding (ruimte : Art2_27_Ruimte) (h : Art2_32_Handel) : Prop :=
  art2_27_isOpenbareInrichting ruimte = true ∧
    (Wetgeving.WetboekVanStrafrecht.art437_lid1_handelaar
        Wetgeving.UitvoeringsbesluitArt437.aanwijzing h.dader ∨
      ∃ n, h.namens = some n ∧ Wetgeving.WetboekVanStrafrecht.art437_lid2_optredendVoor
        Wetgeving.UitvoeringsbesluitArt437.aanwijzing n True) ∧
    h.transactie = true ∧ h.toegestaanDoor.any art2_27_lid3_exploitant = true

/-- Het Uitvoeringsbesluit beslist: verkoop door een handelaar in tweedehands spullen valt onder 2:32,
verkoop door iemand die alleen nieuwe, niet genoemde waar verkoopt niet. 2:27 beslist wie exploitant
is: staat alleen een gast het toe, dan geldt 2:32 niet. -/
example :
    let cafe := art2_27_voorbeeldCafe
    let exploitant : Art2_27_Betrokkene := { voorRekeningEnRisico := true }
    art2_32_overtreding cafe { dader := ⟨true, [.gebruikt]⟩, toegestaanDoor := [exploitant] } ∧
    ¬ art2_32_overtreding cafe { dader := ⟨true, [.overig]⟩, toegestaanDoor := [exploitant] } ∧
    ¬ art2_32_overtreding cafe { dader := ⟨true, [.gebruikt]⟩, toegestaanDoor := [{}] } := by
  refine ⟨⟨by decide, .inl (by decide), rfl, by decide⟩, fun h => ?_,
    fun h => absurd h.2.2.2 (by decide)⟩
  rcases h.2.1 with h | ⟨n, h, _⟩
  · exact absurd h (by decide)
  · cases h

/-! ## APV 2:28h Gronden (vervolg): overtreding van de afdeling -/

/-- Wat een exploitant of leidinggevende doet of nalaat, met de feiten voor elk gebod en verbod van
afdeling 4 dat zich tot hem kan richten (2:28h onder a). De eisen van 2:28d vallen onder b. -/
@[artikel "2:28h"]
inductive Art2_28h_Feit where
  /-- 2:28 lid 1: de inrichting exploiteren. -/
  | exploiteren (locatie : Art2_28_Locatie) (lid3 : Option Art2_28_Lid3_Besluit) (vergunning : Bool)
  /-- 2:28c lid 3: vergunning en aanhangsel in de inrichting. -/
  | stukken (vergunningAanwezig aanhangselAanwezig : Bool)
  /-- 2:28e: geopend houden met deze aanwezigen. -/
  | geopendMet (vergunning : Option Art2_28c_Vergunning) (aanwezigen : List String)
      (verzoeken : List Art2_28f_Verzoek)
  /-- 2:28g lid 1: een wijziging, en of die is gemeld. -/
  | wijzigen (vergund werkelijk : Art2_28c_Omschrijving) (dag : Dag) (melding : Option Dag)
  /-- 2:28i lid 1: de exploitatie beëindigen, en of dat is gemeld. -/
  | beeindigen (object : Wetgeving.Gemeentewet.Art174_Object) (dag : Dag) (melding : Option Art2_28i_Melding)
  /-- 2:29 leden 1, 5 en 7 en 2:30: de inrichting `i` op `t` geopend hebben. -/
  | inrichtingOpen (i : Art2_29_Inrichting) (t : Moment)
  /-- 2:29 leden 2, 6 en 9: het terras op `t` geopend hebben. -/
  | terrasOpen (wm : Wetgeving.WetMilieubeheer.Situatie) (i : Art2_29_Inrichting) (t : Moment)
  /-- 2:31: een gedraging in de inrichting. -/
  | gedraging (g : Art2_31_Gedraging) (i : Art2_29_Inrichting) (personeel : Bool) (t : Moment)
  /-- 2:32: handel toestaan. -/
  | handel (h : Art2_32_Handel)

/-- Het artikel dat bij het feit hoort, beslist of het een overtreding is. -/
def Art2_28h_Feit.overtreedt (r : Art2_27_Ruimte) : Art2_28h_Feit → Prop
  | .exploiteren l lid3 v => art2_28_lid1_verboden r l lid3 v
  | .stukken v a => art2_28c_lid3_nageleefd v a = false
  | .geopendMet v a vs => art2_28e_verboden r true v a vs
  | .wijzigen v w d m => ¬ art2_28g_lid1_nageleefd v w d m
  | .beeindigen o d m => art2_28i_lid1_nageleefd o d m = false
  | .inrichtingOpen i t => art2_29_overtredingInrichting { i with ruimte := r } t ∨
      art2_30_overtreding { i with ruimte := r } t
  | .terrasOpen wm i t => art2_29_lid9_overtredingTerras wm { i with ruimte := r } t True
  | .gedraging g i p t => art2_31_verboden { i with ruimte := r } g p t
  | .handel h => art2_32_overtreding r h

/-- APV 2:28h onder a: de exploitant of een leidinggevende (2:27) overtreedt een bepaling van de
afdeling. -/
@[artikel "2:28h"]
def art2_28h_a (r : Art2_27_Ruimte) (feiten : List (Art2_27_Betrokkene × Art2_28h_Feit)) : Prop :=
  art2_27_isOpenbareInrichting r = true ∧ ∃ f ∈ feiten,
    (art2_27_lid3_exploitant f.1 = true ∨ art2_27_lid4_leidinggevende f.1 = true) ∧ f.2.overtreedt r

/-- De artikelen van de afdeling beslissen. Een café dat vrijdag om 03.00 uur open is, geeft een grond;
met een ontheffing of om 00.30 uur niet. Doet een gast iets, dan is er geen grond. -/
example :
    let cafe := art2_27_voorbeeldCafe
    let exploitant : Art2_27_Betrokkene := { voorRekeningEnRisico := true }
    let nacht : Moment := .inPeilweek .vrijdag 3 0
    let open_ (o : Option Ontheffing) (t : Moment) : Art2_28h_Feit :=
      .inrichtingOpen { ruimte := cafe, ontheffing := o } t
    art2_28h_a cafe [(exploitant, open_ none nacht)] ∧
    ¬ art2_28h_a cafe [(exploitant,
      open_ (some ⟨.inPeilweek .vrijdag 1 0, .inPeilweek .vrijdag 4 0⟩) nacht)] ∧
    ¬ art2_28h_a cafe [(exploitant, open_ none (.inPeilweek .vrijdag 0 30))] ∧
    ¬ art2_28h_a cafe [({}, open_ none nacht)] := by
  simp only [art2_28h_a, List.mem_singleton, exists_eq_left, Art2_28h_Feit.overtreedt]
  decide +kernel

/-- APV 2:28h: facultatieve gronden a–g. Onder c–f zijn feiten en oordelen die de burgemeester
vaststelt; a, b en g volgen uit de andere artikelen van de afdeling. De herhaalde weigeringen komen uit
één dossier. -/
@[artikel "2:28h"]
def art2_28h_kanIngrijpen (r : Art2_27_Ruimte)
    (feiten : List (Art2_27_Betrokkene × Art2_28h_Feit)) (personen : List Art2_28d_Persoon)
    (verzoeken : List Art2_28h_Verzoek) (op : Datum)
    (gevaarActiviteiten strafbareFeiten discriminatie vreesGevaar : Prop) : Prop :=
  art2_28h_a r feiten ∨ art2_28h_b personen op = true ∨ gevaarActiviteiten ∨ strafbareFeiten ∨
    discriminatie ∨ vreesGevaar ∨ art2_28h_g verzoeken op.nr = true

/-! ## APV 2:33 Het college als bevoegd bestuursorgaan -/

/-- Voor een publiek gebouw of erf blijft de burgemeester bevoegd, in lijn met art. 174 lid 3
Gemeentewet. -/
theorem art2_33_volgt_art174 (o : Wetgeving.Gemeentewet.Art174_Object) (a : Art2_33_Artikel)
    (h : Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o = true) :
    (Wetgeving.Gemeentewet.art174_lid3_uitvoerder o).map Bestuursorgaan.vanGemeentewet =
      some (art2_33_bevoegd o a) := by
  simp [Wetgeving.Gemeentewet.art174_lid3_publiekGebouwOfErf o h, art2_33_bevoegd, h,
    Bestuursorgaan.vanGemeentewet]

/-- Voor een inrichting die geen publiek gebouw is (bijvoorbeeld alleen een terras of een
maaltijdbezorger zonder publieksruimte), verleent het college de exploitatievergunning,
hoewel 2:28 lid 1 "vergunning van de burgemeester" zegt. -/
example : art2_33_bevoegd {} .a2_28 = .college := by decide
example : art2_33_bevoegd { voorPubliekOpenstaandGebouw := true } .a2_28 = .burgemeester := by
  decide

end Wetgeving.APVNissewaard2020.H2
