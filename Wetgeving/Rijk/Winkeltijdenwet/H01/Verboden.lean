import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester

/-!
# Winkeltijdenwet, art. 1–3 en 9: winkel, verboden en gemeentelijke afwijkingen

Bron: BWBR0007952, toestand 1 januari 2022 (`BWBR0007952_2022-01-01_0.xml` uit de
BWB-repository), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0007952/2024-02-09>

De wet heeft geen hoofdstukken; de artikelen zijn doorlopend genummerd. Alles staat in `H01`.

Keuzes:
* Een tijdstip is de kloktijd in minuten sinds middernacht, met de kenmerken van die
  kalenderdag (zondag, en welke dagen van art. 2 lid 1 onder b het is). De kalender zelf
  (welke datum Goede Vrijdag of Hemelvaartsdag is) is invoer.
* "na 19 uur", "voor 6 uur" en "na 22 uur" volgen de halfopen lezing van de APV
  (`Wetgeving.APVNissewaard2020.tussen`): om precies 19.00 uur geldt het verbod al, om precies 6.00 uur niet meer.
* "werkdagen" (lid 1 onder c, art. 9) definieert de wet niet. We lezen het als: een dag die
  geen zondag is. Zie `art9_grens` voor de gevolgen van die keuze.
-/

namespace Wetgeving.Winkeltijdenwet

/-- Wtw art. 1: "winkel: een voor het publiek toegankelijke besloten ruimte, waarin goederen
aan particulieren plegen te worden verkocht." De drie kenmerken zijn invoer. -/
@[artikel "1"]
def art1_winkel (voorPubliekToegankelijk beslotenRuimte goederenAanParticulierenVerkocht : Bool) :
    Bool :=
  voorPubliekToegankelijk && beslotenRuimte && goederenAanParticulierenVerkocht

/-- Wtw art. 1: "goederen": roerende lichamelijke zaken, behalve wettige betaalmiddelen. -/
@[artikel "1"]
def art1_goed (roerendLichamelijk wettigBetaalmiddel : Bool) : Bool :=
  roerendLichamelijk && !wettigBetaalmiddel

/-- Wtw art. 1: "particulier": wie een goed koopt anders dan in de uitoefening van een beroep
of bedrijf. -/
@[artikel "1"]
def art1_particulier (kooptInBeroepOfBedrijf : Bool) : Bool := !kooptInBeroepOfBedrijf

/-- De dagen van art. 2 lid 1 onder b. -/
inductive Feestdag where
  | nieuwjaarsdag
  | goedeVrijdag
  | tweedePaasdag
  | hemelvaartsdag
  | tweedePinksterdag
  | vierentwintigDecember
  | eersteKerstdag
  | tweedeKerstdag
  | vierMei
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 onder b: vanaf welke minuut van de dag het verbod geldt. Goede Vrijdag,
24 december en 4 mei gelden alleen "na 19 uur", de andere dagen de hele dag. -/
@[artikel "2" 1]
def Feestdag.vanaf : Feestdag → Nat
  | .goedeVrijdag | .vierentwintigDecember | .vierMei => 19 * 60
  | _ => 0

/-- De dag geldt de hele dag (en niet alleen 's avonds). -/
def Feestdag.heleDag (f : Feestdag) : Bool := f.vanaf == 0

/-- Een tijdstip met de kenmerken van de dag die art. 2 gebruikt. Een dag kan meer dan één
dag uit onder b zijn (4 mei kan op Hemelvaartsdag vallen), en een zondag zijn. -/
structure Tijdstip where
  zondag : Bool
  feestdagen : List Feestdag := []
  /-- Minuten sinds middernacht. -/
  minuut : Nat
  deriving DecidableEq, Repr

/-- De verboden van art. 2. Lid 1 gaat over een winkel; lid 2 over verkoop buiten een winkel. -/
inductive Verbod where
  | lid1a
  | lid1b
  | lid1c
  | lid2
  deriving DecidableEq, Repr

/-- Wtw art. 2 lid 1 onder a: op zondag. -/
@[artikel "2" 1]
def art2_lid1a (t : Tijdstip) : Bool := t.zondag

/-- Wtw art. 2 lid 1 onder b: op de genoemde dagen, voor Goede Vrijdag, 24 december en 4 mei
pas na 19 uur. -/
@[artikel "2" 1]
def art2_lid1b (t : Tijdstip) : Bool :=
  t.feestdagen.any fun f => decide (f.vanaf ≤ t.minuut)

/-- Wtw art. 2 lid 1 onder c: op werkdagen voor 6 uur en na 22 uur. -/
@[artikel "2" 1]
def art2_lid1c (t : Tijdstip) : Bool :=
  !t.zondag && (decide (t.minuut < 6 * 60) || decide (22 * 60 ≤ t.minuut))

/-- Wtw art. 2 lid 1: het verbod `v` geldt op tijdstip `t`. Lid 2 gebruikt "de in het eerste
lid bedoelde dagen en tijden", dus dezelfde momenten als lid 1. -/
@[artikel "2"]
def art2_geldt : Verbod → Tijdstip → Bool
  | .lid1a, t => art2_lid1a t
  | .lid1b, t => art2_lid1b t
  | .lid1c, t => art2_lid1c t
  | .lid2, t => art2_lid1a t || art2_lid1b t || art2_lid1c t

/-- De verboden van lid 1, voor een winkel. -/
@[artikel "2" 1]
def art2_lid1_verboden : List Verbod := [.lid1a, .lid1b, .lid1c]

/-- Wtw art. 2 lid 1: een winkel mag op `t` niet voor het publiek geopend zijn. -/
@[artikel "2" 1]
def art2_lid1_gesloten (t : Tijdstip) : Bool :=
  art2_lid1_verboden.any fun v => art2_geldt v t

/-- Te koop aanbieden of verkopen, met de feiten die art. 2 lid 2 en de begrippen van art. 1 gebruiken. -/
structure Verkoop where
  inUitoefeningBedrijf : Bool
  inWinkel : Bool
  /-- Art. 1 "goederen": het aangebodene is een roerende lichamelijke zaak. -/
  roerendLichamelijk : Bool
  /-- Art. 1 "goederen": het is een wettig betaalmiddel. -/
  wettigBetaalmiddel : Bool := false
  /-- Art. 1 "particulier": de koper handelt in de uitoefening van een beroep of bedrijf. -/
  koperInBeroepOfBedrijf : Bool
  rechtstreekseAanraking : Bool
  deriving DecidableEq, Repr

/-- Wtw art. 2 lid 2: het verbod om in de uitoefening van een bedrijf, anders dan in een winkel, goederen
te koop aan te bieden of te verkopen aan en in rechtstreekse aanraking met particulieren, op de dagen en
tijden van lid 1. -/
@[artikel "2" 2]
def art2_lid2_verboden (v : Verkoop) (t : Tijdstip) : Bool :=
  v.inUitoefeningBedrijf && !v.inWinkel && art1_goed v.roerendLichamelijk v.wettigBetaalmiddel &&
    art1_particulier v.koperInBeroepOfBedrijf && v.rechtstreekseAanraking && art2_geldt .lid2 t

/-- Lid 2 geldt precies op de momenten van lid 1. -/
theorem art2_lid2_zelfdeTijden (t : Tijdstip) : art2_geldt .lid2 t = art2_lid1_gesloten t := by
  simp [art2_geldt, art2_lid1_gesloten, art2_lid1_verboden, Bool.or_assoc]

/-- Een marktkoopman die goederen rechtstreeks aan particulieren verkoopt, moet stoppen op precies de
momenten waarop een winkel dicht moet zijn. -/
theorem art2_lid2_kraamAlsWinkel (t : Tijdstip) :
    art2_lid2_verboden
      { inUitoefeningBedrijf := true, inWinkel := false, roerendLichamelijk := true,
        koperInBeroepOfBedrijf := false, rechtstreekseAanraking := true } t = art2_lid1_gesloten t := by
  rw [← art2_lid2_zelfdeTijden]
  simp [art2_lid2_verboden, art1_goed, art1_particulier]

/-- Lid 2 treft alleen goederen die een particulier koopt. Diensten, geldwissel en verkoop aan een
ondernemer vallen er op elk tijdstip buiten. -/
theorem art2_lid2_alleenGoederenAanParticulier (v : Verkoop) (t : Tijdstip)
    (h : art2_lid2_verboden v t = true) :
    v.roerendLichamelijk = true ∧ v.wettigBetaalmiddel = false ∧ v.koperInBeroepOfBedrijf = false := by
  simp only [art2_lid2_verboden, art1_goed, art1_particulier, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.2.1, h.1.1.1.2.2, h.1.1.2⟩

/-! ## Art. 3: vrijstelling en ontheffing door de gemeente -/

/-- Wtw art. 3 lid 1: de raad verleent bij verordening vrijstelling. -/
@[artikel "3" 1]
def art3_lid1_vrijstellingsorgaan : Gemeentewet.Orgaan := .raad

/-- Wtw art. 3 lid 2: de raad kan aan burgemeester en wethouders de bevoegdheid geven om op
verzoek ontheffing te verlenen. -/
@[artikel "3" 2]
def art3_lid2_ontheffingsorgaan : Gemeentewet.Orgaan := .college

/-- Wtw art. 3 lid 2: de voorwaarden voor een ontheffingsbevoegdheid van het college. De wet
vraagt dat de verordening "de gevallen" aanwijst en regels stelt; of dat zo is, is invoer. -/
@[artikel "3" 2]
def art3_lid2_bevoegdheidVerleend (bijVerordening gevallenAangewezen opVerzoek : Bool) : Bool :=
  bijVerordening && gevallenAangewezen && opVerzoek

/-- Wtw art. 2 met art. 3 (en art. 6 en 8 via `vrijgesteld` en `ontheffing`): een open winkel
is in overtreding als een verbod van lid 1 geldt dat niet door een vrijstelling of ontheffing
is opgeheven. Art. 3 lid 3: beperkingen zitten in de predicaten zelf. -/
@[artikel "2" 1]
def art2_lid1_overtreding (vrijgesteld ontheffing : Verbod → Tijdstip → Bool) (t : Tijdstip) :
    Bool :=
  art2_lid1_verboden.any fun v => art2_geldt v t && !vrijgesteld v t && !ontheffing v t

/-- Zonder vrijstelling of ontheffing is de overtreding precies art. 2 lid 1. -/
theorem art2_lid1_overtreding_zonder (t : Tijdstip) :
    art2_lid1_overtreding (fun _ _ => false) (fun _ _ => false) t = art2_lid1_gesloten t := by
  simp [art2_lid1_overtreding, art2_lid1_gesloten]

/-! ## Art. 9: grens voor gemeentelijke verordeningen -/

/-- Wtw art. 9: verordeningen "kunnen geen betrekking hebben op de openingstijden van winkels op
werkdagen tussen 6 uur en 22 uur". Met werkdag als "geen zondag". -/
@[artikel "9"]
def art9_buitenBereik (t : Tijdstip) : Bool :=
  !t.zondag && decide (6 * 60 ≤ t.minuut) && decide (t.minuut < 22 * 60)

/-- Art. 9 en art. 2 lid 1 onder b botsen als werkdag "geen zondag" betekent: om 10.00 uur op
Hemelvaartsdag (een donderdag) geldt het verbod van onder b, maar valt het moment ook onder
art. 9. Een verordening kan het verbod dan volgens de letter niet opheffen, ook niet via
art. 3. Bedoeld lijkt: art. 9 beschermt alleen de tijden waarop art. 2 de winkel openlaat
(zie `art9_grens`). -/
theorem art9_botstMet_lid1b :
    let t : Tijdstip := { zondag := false, feestdagen := [.hemelvaartsdag], minuut := 10 * 60 }
    art9_buitenBereik t = true ∧ art2_lid1b t = true := by decide

/-- De doelgerichte lezing van art. 9: een verordening mag niets regelen op een werkdag tussen
6 en 22 uur waarop geen verbod van art. 2 lid 1 geldt. Een vrijstelling of ontheffing die
alleen een geldend verbod opheft, voldoet daar altijd aan. -/
@[artikel "9"]
def art9_grens (t : Tijdstip) : Bool := art9_buitenBereik t && !art2_lid1_gesloten t

/-- Op momenten binnen de grens van art. 9 is een winkel volgens art. 2 lid 1 nooit gesloten.
Een verordening hoeft daar dus ook niets op te heffen. -/
theorem art9_grens_open (t : Tijdstip) (h : art9_grens t = true) :
    art2_lid1_gesloten t = false := by
  simp [art9_grens] at h
  exact h.2

end Wetgeving.Winkeltijdenwet
