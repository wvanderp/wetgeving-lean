import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.AanwijzingsbesluitStandplaatsenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Bijlage1.BebouwdeKommen
import Basis.Looptijd

/-!
# Nadere regels standplaatsen Nissewaard 2023 (CVDR701460/2)

Besluit van het college van 26 september 2023 (Gemeenteblad 2023, 426429), bijlage 1 gewijzigd op
28 november 2023 (Gemeenteblad 2023, 513566). Versie 2 geldt sinds 9 december 2023.
Uitwerking van APV 5:18 leden 2 en 5.
-/

namespace Wetgeving.NadereRegelsStandplaatsenNissewaard

open Wetgeving.APVNissewaard2020.Bijlage1 (Kern)
open AanwijzingsbesluitStandplaatsenNissewaard (Plek)

/-- Versie 1 gold vanaf 6 oktober 2023; versie 2 wijzigde alleen de kaarten van bijlage 1. -/
@[artikel "14"]
def art14_looptijd : Looptijd := ⟨⟨2023, 10, 6⟩, none⟩

/-- De versie met de kaarten die op de peildatum gelden. -/
@[artikel "14"]
def art14_looptijdVersie2 : Looptijd := ⟨⟨2023, 12, 9⟩, none⟩

/-! ## Bijlage 1 en art. 2: locaties -/

/-- Bijlage 1: de zeventien locaties, in de volgorde van de tabel. -/
inductive Locatie where
  | nicoDeRegtplein | breedstraat | waterland | maaswijk | groenewoud | plateau | akkerhof
  | rozemarijndonk | uitstraat | nieuwstraat | metroCentrum | theaterplein | churchilllaan
  | donaulaan | baljuwlaan | abbenbroekRing | stAnthonieplein
  deriving DecidableEq, Repr

def Locatie.alle : List Locatie :=
  [.nicoDeRegtplein, .breedstraat, .waterland, .maaswijk, .groenewoud, .plateau, .akkerhof,
    .rozemarijndonk, .uitstraat, .nieuwstraat, .metroCentrum, .theaterplein, .churchilllaan,
    .donaulaan, .baljuwlaan, .abbenbroekRing, .stAnthonieplein]

/-- De kern volgens bijlage 1. -/
def Locatie.kern : Locatie → Kern
  | .nicoDeRegtplein => .heenvliet
  | .breedstraat => .zuidland
  | .abbenbroekRing => .abbenbroek
  | .stAnthonieplein => .geervliet
  | _ => .spijkenisse

/-- De seizoensproducten van art. 1 lid 3. -/
inductive Seizoen where
  | haring | oliebollen | kerstbomen | koekEnZopie
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: vaste, seizoens- of tijdelijke standplaats. -/
@[artikel "1" 1]
inductive Soort where
  | vast
  | seizoen (s : Seizoen)
  | tijdelijk
  deriving DecidableEq, Repr

/-- Bijlage 1: per locatie het aantal vaste plaatsen, de seizoensplaatsen (elk met de toegestane
producten) en het aantal tijdelijke plaatsen. -/
structure Capaciteit where
  vast : Nat := 0
  seizoen : List (List Seizoen) := []
  tijdelijk : Nat := 0
  deriving DecidableEq, Repr

/-- Bijlage 1. Bij Maaswijk ("2 seizoensstandplaatsen (haring en kerstbomen)") lezen wij: één
voor haring en één voor kerstbomen, zoals in het besluit van 2017. -/
def bijlage1 : Locatie → Capaciteit
  | .nicoDeRegtplein => { vast := 3, seizoen := [[.oliebollen, .haring]] }
  | .breedstraat | .groenewoud | .abbenbroekRing | .stAnthonieplein => { vast := 1 }
  | .waterland => { vast := 2, seizoen := [[.oliebollen, .haring]] }
  | .maaswijk => { vast := 2, seizoen := [[.haring], [.kerstbomen]] }
  | .plateau | .theaterplein => { tijdelijk := 1 }
  | .akkerhof | .rozemarijndonk => { vast := 1, seizoen := [[.oliebollen, .haring]] }
  | .uitstraat => { tijdelijk := 2 }
  | .nieuwstraat => { vast := 1, seizoen := [[.haring]] }
  | .metroCentrum => { seizoen := [[.oliebollen, .haring]] }
  | .churchilllaan | .donaulaan | .baljuwlaan => { seizoen := [[.koekEnZopie]] }

/-- Het aantal plaatsen voor een soort op een locatie. -/
def Capaciteit.aantal (c : Capaciteit) : Soort → Nat
  | .vast => c.vast
  | .tijdelijk => c.tijdelijk
  | .seizoen s => (c.seizoen.filter (·.contains s)).length

/-- Art. 2 lid 1: alleen op een locatie uit bijlage 1 kan vergunning worden verleend. Bijlage 1
bepaalt ook voor welke soort. Lid 2 (`andersAangewezen`): wegens omstandigheden kan een andere
locatie worden aangewezen. Koppelpunt voor de nadere regels van APV 5:18 lid 5. -/
@[artikel "2" 1]
def art2_locatieToegestaan (l : Option Locatie) (s : Soort) (andersAangewezen : Bool := false) :
    Bool :=
  andersAangewezen || l.any (fun l => decide (0 < (bijlage1 l).aantal s))

/-- Buiten bijlage 1 is zonder besluit van lid 2 geen standplaats mogelijk. -/
theorem art2_buitenBijlage (s : Soort) : art2_locatieToegestaan none s = false := rfl

/-- In totaal zijn er veertien vaste, elf seizoens- en vier tijdelijke plaatsen. -/
theorem bijlage1_totalen :
    (Locatie.alle.map fun l => (bijlage1 l).vast).sum = 14 ∧
    (Locatie.alle.map fun l => (bijlage1 l).seizoen.length).sum = 11 ∧
    (Locatie.alle.map fun l => (bijlage1 l).tijdelijk).sum = 4 := by decide

/-- De plek van het ingetrokken besluit van 2017. Het Uitplein heet nu Uitstraat (zelfde
kaartnummer 99-58-2115); Toldam is Heenvliet, waar nu het Nico de Regtplein is aangewezen, maar
of dat dezelfde plek is, staat niet in de tekst: daarom `none`. -/
def Locatie.in2017 : Locatie → Option Plek
  | .breedstraat => some .breedstraat
  | .waterland => some .waterland
  | .maaswijk => some .maaswijk
  | .groenewoud => some .groenewoud
  | .plateau => some .plateau
  | .akkerhof => some .akkerhof
  | .rozemarijndonk => some .rozemarijndonk
  | .uitstraat => some .uitplein
  | .nieuwstraat => some .nieuwstraat
  | .metroCentrum => some .metroCentrum
  | .theaterplein => some .theaterplein
  | .churchilllaan => some .churchilllaan
  | .donaulaan => some .donaulaan
  | .baljuwlaan => some .baljuwlaan
  | .nicoDeRegtplein | .abbenbroekRing | .stAnthonieplein => none

/-- De Vondelsingel (haring en oliebollen in 2017) is niet teruggekeerd. -/
theorem vondelsingel_vervallen (l : Locatie) : l.in2017 ≠ some .vondelsingel := by
  cases l <;> decide

/-! ## Art. 1: duur en dagen -/

/-- Art. 1 lid 3: valt de dag in het seizoen? `startHaring`: de dag waarop het haringseizoen
landelijk begint; `kanSchaatsen`: er kan in de directe nabijheid worden geschaatst. -/
@[artikel "1" 3]
def art1_lid3_inSeizoen (startHaring : Option Datum) (kanSchaatsen : Bool) (d : Datum) :
    Seizoen → Bool
  | .haring => startHaring.any fun s => decide (s.nr ≤ d.nr) && decide (d.nr < s.nr + weken 12)
  | .oliebollen => decide (10 ≤ d.maand) || (d.maand == 1 && decide (d.dag ≤ 15))
  | .kerstbomen => d.maand == 12
  | .koekEnZopie => kanSchaatsen

/-- Het gevraagde gebruik. -/
structure Gebruik where
  soort : Soort
  /-- Duur van de vergunning in maanden. -/
  duurMaanden : Nat
  /-- Vaste dagen per week (vast en seizoen). -/
  dagenPerWeek : Nat := 0
  /-- Totaal aantal dagen (tijdelijk). -/
  dagenTotaal : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 1 leden 2–4: ten hoogste vijftien jaar met minstens één (vast) of twee (seizoen) vaste
dagen per week; tijdelijk ten hoogste een jaar en 1 tot en met 24 dagen. -/
@[artikel "1"]
def art1_duurToegestaan (g : Gebruik) : Bool :=
  match g.soort with
  | .vast => decide (g.duurMaanden ≤ 180 ∧ 1 ≤ g.dagenPerWeek)
  | .seizoen _ => decide (g.duurMaanden ≤ 180 ∧ 2 ≤ g.dagenPerWeek)
  | .tijdelijk => decide (g.duurMaanden ≤ 12 ∧ 1 ≤ g.dagenTotaal ∧ g.dagenTotaal ≤ 24)

/-- Op 9 februari 2024 loopt geen seizoen met vaste data. -/
example : art1_lid3_inSeizoen none false ⟨2024, 2, 9⟩ .oliebollen = false ∧
    art1_lid3_inSeizoen none false ⟨2024, 2, 9⟩ .kerstbomen = false := by decide

/-! ## Art. 4: aanvraag -/

/-- Art. 4 lid 2 onder a–g. -/
@[artikel "4" 2]
inductive Aanvraaggegeven where
  | persoonsgegevens | identiteitsbewijs | uittrekselHandelsregister | plaatsDagenTijden
  | goederenOfDoel | fotoEnAfmetingen | stroom
  deriving DecidableEq, Repr

def Aanvraaggegeven.alle : List Aanvraaggegeven :=
  [.persoonsgegevens, .identiteitsbewijs, .uittrekselHandelsregister, .plaatsDagenTijden,
    .goederenOfDoel, .fotoEnAfmetingen, .stroom]

/-- Art. 4 lid 2 onder c: het uittreksel is niet ouder dan zes maanden. -/
@[artikel "4" 2]
def art4_uittrekselActueel (afgifte aanvraag : Datum) : Bool :=
  decide (aanvraag.nr ≤ (afgifte.plusMaanden 6).nr)

/-- Art. 4: op het vastgestelde formulier en met alle gegevens. Koppelpunt bij
`Wetgeving.APVNissewaard2020.H5.art5_18_lid2_aanvraagOpFormulier`; het formulier zelf is niet gevonden. -/
@[artikel "4"]
def art4_volledig (opFormulier : Bool) (verstrekt : Aanvraaggegeven → Bool) : Bool :=
  opFormulier && Aanvraaggegeven.alle.all verstrekt

/-- Het vastgestelde aanvraagformulier: niet teruggevonden. -/
def formulier : Vindstatus := .nietGevonden

/-! ## Art. 5 en 6: verdeling -/

/-- Een volledige aanvraag voor dezelfde locatie en dag: ontvangstdag en punten (bijlage 2). -/
structure Aanvraag where
  ontvangen : Dag
  punten : Nat
  deriving DecidableEq, Repr

/-- Art. 5: `a` gaat voor op `b`: eerder ontvangen, of op dezelfde dag met meer punten. -/
@[artikel "5"]
def art5_gaatVoor (a b : Aanvraag) : Bool :=
  decide (a.ontvangen < b.ontvangen) || (a.ontvangen == b.ontvangen && decide (b.punten < a.punten))

/-- Art. 5 lid 2: alleen bij gelijke dag én gelijke punten wordt geloot. -/
@[artikel "5" 2]
def art5_lid2_loting (a b : Aanvraag) : Bool := !art5_gaatVoor a b && !art5_gaatVoor b a

theorem art5_loting_iff (a b : Aanvraag) :
    art5_lid2_loting a b = true ↔ a.ontvangen = b.ontvangen ∧ a.punten = b.punten := by
  obtain ⟨da, pa⟩ := a
  obtain ⟨db, pb⟩ := b
  simp only [art5_lid2_loting, art5_gaatVoor, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hd : da = db := Nat.le_antisymm (Nat.le_of_not_lt h3) (Nat.le_of_not_lt h1)
    subst hd
    simp only [ne_eq, not_true_eq_false, false_or] at h2 h4
    exact ⟨rfl, Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h4)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Een vroege aanvraag met nul punten wint van een latere met het maximum: punten tellen bij
beschikbare plaatsen pas als aanvragen op dezelfde dag binnenkomen. -/
example : art5_gaatVoor ⟨10, 0⟩ ⟨11, 31⟩ = true := by decide

/-- Bijlage 2: de zes kwaliteitscriteria met de punten per onderdeel. -/
def bijlage2_punten : List (String × Nat × List Nat) := [
  ("Toegevoegde waarde", 8, [2, 2, 2, 2]),
  ("Presentatie", 5, [2, 1, 1, 1]),
  ("Dienstverlening", 5, [1, 1, 1, 2]),
  ("Maatschappelijke betrokkenheid", 6, [2, 1, 1, 2]),
  ("Ervaring", 3, [2, 1]),
  ("Gedrag", 4, [2, 2])]

/-- De onderdelen tellen op tot de genoemde totalen; het maximum is 31 punten. -/
theorem bijlage2_sluit :
    bijlage2_punten.all (fun c => c.2.2.sum == c.2.1) = true ∧
      (bijlage2_punten.map (·.2.1)).sum = 31 := by decide

/-! ## Art. 7 en 9: weigering -/

/-- Art. 7 lid 1: wie een vergunning kan krijgen. -/
@[artikel "7" 1]
structure Aanvrager where
  natuurlijkPersoonInHandelsregister : Bool
  geboren : Datum
  handelingsbekwaam : Bool
  arbeidsgerechtigd : Bool

@[artikel "7" 1]
def art7_lid1_voldoet (a : Aanvrager) (op : Datum) : Bool :=
  a.natuurlijkPersoonInHandelsregister && Datum.leeftijdBereikt a.geboren op 18 &&
    a.handelingsbekwaam && a.arbeidsgerechtigd

/-- De feiten voor de verplichte weigeringsgronden van art. 9 lid 2. -/
structure Weigeringsfeiten where
  /-- Onder a: de locatie en dag zijn niet beschikbaar (art. 3 leden 2 en 3). -/
  nietBeschikbaar : Bool
  /-- Onder b: dag waarop dezelfde houder eerder een volledige aanvraag voor een tijdelijke
  standplaats op dezelfde locatie deed. -/
  eerdereTijdelijkeAanvraag : Option Datum
  /-- Onder c: het verkoopmiddel is groter dan de vrijgekomen standplaats. -/
  verkoopmiddelTeGroot : Bool

/-- Art. 9 lid 2 onder b en art. 1 lid 4: binnen een jaar na de eerdere volledige aanvraag. -/
@[artikel "9" 2]
def art9_lid2_b_binnenJaar (eerder nu : Datum) : Bool :=
  decide (eerder.nr ≤ nu.nr ∧ nu.nr < (eerder.plusJaren 1).nr)

/-- Art. 9 lid 2: wanneer de vergunning "in ieder geval" wordt geweigerd. -/
@[artikel "9" 2]
def art9_lid2_weigeren (s : Soort) (f : Weigeringsfeiten) (nu : Datum) : Bool :=
  f.nietBeschikbaar || f.verkoopmiddelTeGroot ||
    (s == .tijdelijk && f.eerdereTijdelijkeAanvraag.any (art9_lid2_b_binnenJaar · nu))

/-- Voldoet een aanvraag aan de nadere regels? De hardheidsclausule van art. 12 blijft een
oordeel van het college (`hardheidsclausule`). -/
def voldoetAanNadereRegels (l : Option Locatie) (andersAangewezen : Bool) (g : Gebruik)
    (a : Aanvrager) (f : Weigeringsfeiten) (nu : Datum) (hardheidsclausule : Bool := false) : Bool :=
  hardheidsclausule ||
    (art2_locatieToegestaan l g.soort andersAangewezen && art1_duurToegestaan g &&
      art7_lid1_voldoet a nu && !art9_lid2_weigeren g.soort f nu)

/-! ## Art. 8 en 11 -/

/-- Art. 8 lid 4: overdracht aanvragen tot drie maanden na de gebeurtenis. -/
@[artikel "8" 4]
def art8_lid4_tijdig (gebeurtenis aanvraag : Datum) : Bool :=
  decide (gebeurtenis.nr ≤ aanvraag.nr ∧ aanvraag.nr ≤ (gebeurtenis.plusMaanden 3).nr)

/-- Art. 8 lid 1 en 2: de gebeurtenis die overdracht mogelijk maakt. -/
@[artikel "8"]
inductive Art8_Aanleiding where
  /-- lid 1 a -/
  | bedrijfsbeeindiging
  /-- lid 1 b -/
  | pensioenleeftijd
  /-- lid 1 c -/
  | arbeidsongeschikt
  /-- lid 2 -/
  | overlijden
  deriving DecidableEq, Repr

/-- Art. 8 lid 3: de verhouding van de verkrijger tot de vergunninghouder. -/
@[artikel "8" 3]
inductive Art8_Verkrijger where
  /-- a: bloed- of aanverwant in deze graad -/
  | verwant (graad : Nat)
  /-- b: mede-eigenaar van het bedrijf sinds deze dag -/
  | medeEigenaar (sinds : Datum)
  | ander
  deriving DecidableEq, Repr

/-- Een verzoek om een standplaatsvergunning over te dragen. -/
@[artikel "8"]
structure Art8_Overdracht where
  aanleiding : Art8_Aanleiding
  gebeurtenis : Datum
  aanvraag : Datum
  verkrijger : Art8_Verkrijger
  persoon : Aanvrager

/-- Art. 8 lid 3. -/
@[artikel "8" 3]
def art8_lid3_magVerkrijgen (v : Art8_Verkrijger) (op : Datum) : Bool :=
  match v with
  | .verwant g => decide (g = 1 ∨ g = 2)
  | .medeEigenaar sinds => decide ((sinds.plusJaren 1).nr < op.nr)
  | .ander => false

/-- Art. 8: de standplaatsvergunning kan worden overgedragen. De eis van art. 7 lid 1 staat alleen in lid
1; bij overlijden noemt lid 2 haar niet. -/
@[artikel "8"]
def art8_overdraagbaar (o : Art8_Overdracht) : Bool :=
  art14_looptijd.geldtOp o.aanvraag && art8_lid4_tijdig o.gebeurtenis o.aanvraag &&
    art8_lid3_magVerkrijgen o.verkrijger o.aanvraag &&
    (o.aanleiding == .overlijden || art7_lid1_voldoet o.persoon o.aanvraag)

/-- Art. 11 lid 1: verboden zonder voorschrift in de vergunning. -/
@[artikel "11" 1]
inductive Handeling where
  | versterktGeluid
  | brandstofaggregaat
  | losReclamebord
  /-- Een terras met zoveel statafels en andere voorwerpen in de directe nabijheid. -/
  | terras (statafels andereVoorwerpen : Nat)
  deriving DecidableEq, Repr

@[artikel "11" 1]
def art11_lid1_verboden (h : Handeling) (voorschriftStaatToe : Bool) : Bool :=
  !voorschriftStaatToe && match h with
    | .terras n overig => decide (2 < n ∨ 0 < overig)
    | _ => true

/-- Art. 11 lid 2: ontruimd binnen een uur na de verkoop, behalve een seizoensstandplaats. -/
@[artikel "11" 2]
def art11_lid2_overtreden (s : Soort) (minutenNaVerkoop : Nat) (afwijkingLid3 : Bool := false) :
    Bool :=
  !afwijkingLid3 && decide (60 < minutenNaVerkoop) &&
    match s with | .seizoen _ => false | _ => true

/-- Twee statafels mogen, een derde of een stoel niet. -/
example : art11_lid1_verboden (.terras 2 0) false = false ∧
    art11_lid1_verboden (.terras 3 0) false = true ∧
    art11_lid1_verboden (.terras 1 1) false = true := by decide

/-- De regeling geldt op de peildatum, met de nieuwe kaarten. -/
theorem geldtOpPeildatum : art14_looptijd.geldtOp peildatum = true ∧
    art14_looptijdVersie2.geldtOp peildatum = true := by decide

end Wetgeving.NadereRegelsStandplaatsenNissewaard
