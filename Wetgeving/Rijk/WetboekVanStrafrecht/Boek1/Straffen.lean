import Basis.Verwijzing
import Basis.Tijd

/-!
# Wetboek van Strafrecht, Boek 1: algemene bepalingen over straffen

Bron: BWBR0001854, toestand 1 januari 2024 (`BWBR0001854_2024-01-01_0.xml` uit de
BWB-repository), geldend van 1 januari 2024 tot 1 juli 2024 en dus op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001854/2024-02-09>

De APV gebruikt dit deel via hoofdstuk 6 en 3:

* art. 1 (legaliteit en de gunstigste bepaling bij wetswijziging) via APV 6:1 en 6:6;
* art. 9 (hoofdstraffen en taakstraf) via APV 3:7 lid 1 onder i;
* art. 18 (duur van de hechtenis) en art. 23 (geldboetecategorieën) via de strafmaxima van
  APV 6:1 leden 1–2;
* art. 74 lid 2 onder a (transactie) via APV 3:7 lid 2 onder b;
* art. 91: Boek 1 geldt ook voor feiten die bij verordening strafbaar zijn.

De bedragen van art. 23 lid 4 zijn die per 1 januari 2024 (de toestand vermeldt ze als
"Per 1 januari 2024: € 515" enz.); de tekstbedragen van vóór de indexering staan in
`art23_lid4_bedragVoorIndexering`. Open normen ("passende bestraffing", "gunstigste
bepalingen") zijn invoergegevens.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Boek 2 bevat misdrijven, Boek 3 overtredingen. Bij verordening strafbaar gestelde feiten
zijn overtredingen (art. 154 lid 3 Gemeentewet, `Gemeentewet.art154_lid3_feitsoort`). -/
inductive Feitsoort where
  | misdrijf
  | overtreding
  deriving DecidableEq, Repr

/-! ## Art. 1: legaliteit en verandering van wetgeving -/

/-- Art. 1 lid 1: "Geen feit is strafbaar dan uit kracht van een daaraan voorafgegane
wettelijke strafbepaling." -/
@[artikel "1" 1]
def art1_lid1_strafbaar (voorafgaandeWettelijkeStrafbepaling : Bool) : Bool :=
  voorafgaandeWettelijkeStrafbepaling

/-- Art. 1 lid 2: bij verandering in de wetgeving na het tijdstip van het feit worden de voor
de verdachte gunstigste bepalingen toegepast. Welke bepaling gunstiger is, is een oordeel; we
leggen het vast met een maat `zwaarte` (lager = gunstiger). Bij gelijke zwaarte blijft de oude
bepaling gelden. -/
@[artikel "1" 2]
def art1_lid2_toepasselijk {α : Type} (zwaarte : α → Nat) (oud nieuw : α)
    (gewijzigdNaFeit : Bool) : α :=
  if gewijzigdNaFeit && decide (zwaarte nieuw < zwaarte oud) then nieuw else oud

/-- Zonder wijziging na het feit blijft de bepaling van het tijdstip van het feit gelden. -/
theorem art1_lid2_zonderWijziging {α : Type} (z : α → Nat) (oud nieuw : α) :
    art1_lid2_toepasselijk z oud nieuw false = oud := rfl

/-- Na een wijziging is de toegepaste bepaling nooit zwaarder dan de oude of de nieuwe. -/
theorem art1_lid2_gunstigste {α : Type} (z : α → Nat) (oud nieuw : α) :
    z (art1_lid2_toepasselijk z oud nieuw true) ≤ z oud ∧
      z (art1_lid2_toepasselijk z oud nieuw true) ≤ z nieuw := by
  unfold art1_lid2_toepasselijk
  by_cases h : z nieuw < z oud
  · simp [h, Nat.le_of_lt h]
  · simp [h, Nat.le_of_not_lt h]

/-! ## Art. 9: de straffen -/

/-- Art. 9 lid 1 onder a: de hoofdstraffen. -/
@[artikel "9" 1]
inductive Hoofdstraf where
  | gevangenisstraf
  | hechtenis
  | taakstraf
  | geldboete
  deriving DecidableEq, Repr

/-- Art. 9 lid 1 onder b: de bijkomende straffen. -/
@[artikel "9" 1]
inductive BijkomendeStraf where
  | ontzettingVanRechten
  | verbeurdverklaring
  | openbaarmakingUitspraak
  deriving DecidableEq, Repr

/-- Art. 9 lid 1: een straf is een hoofdstraf of een bijkomende straf. -/
@[artikel "9" 1]
inductive Straf where
  | hoofd (h : Hoofdstraf)
  | bijkomend (b : BijkomendeStraf)
  deriving DecidableEq, Repr

/-- Art. 9 lid 1 onder a: is de straf een hoofdstraf? -/
@[artikel "9" 1]
def art9_lid1_a_hoofdstraf : Straf → Bool
  | .hoofd _ => true
  | .bijkomend _ => false

/-- Vrijheidsstraffen in de zin van art. 9 lid 2: gevangenisstraf en hechtenis. -/
def Hoofdstraf.vrijheidsstraf : Hoofdstraf → Bool
  | .gevangenisstraf | .hechtenis => true
  | _ => false

/-- De geldboete is een hoofdstraf (art. 9 lid 1 onder a, 4°). -/
theorem art9_lid1_a_geldboete : art9_lid1_a_hoofdstraf (.hoofd .geldboete) = true := rfl

/-- Art. 9 lid 2: een taakstraf kan in plaats van de bedreigde straf worden opgelegd bij een
misdrijf bedreigd met vrijheidsstraf of geldboete, en bij een overtreding bedreigd met een
vrijheidsstraf, "behoudens in bij de wet bepaalde gevallen". -/
@[artikel "9" 2]
def art9_lid2_taakstrafMogelijk (soort : Feitsoort) (bedreigdMetVrijheidsstraf
    bedreigdMetGeldboete wettelijkUitgezonderd : Bool) : Bool :=
  !wettelijkUitgezonderd &&
    match soort with
    | .misdrijf => bedreigdMetVrijheidsstraf || bedreigdMetGeldboete
    | .overtreding => bedreigdMetVrijheidsstraf

/-- Een overtreding die alleen met geldboete wordt bedreigd, opent art. 9 lid 2 niet. -/
theorem art9_lid2_alleenGeldboete (b u : Bool) :
    art9_lid2_taakstrafMogelijk .overtreding false b u = false := by
  cases b <;> cases u <;> rfl

/-! ## Art. 18: de duur van de hechtenis -/

/-- Art. 18 lid 1: ten minste een dag. -/
@[artikel "18" 1]
def art18_lid1_minimumDagen : Nat := 1

/-- Art. 18 lid 1: ten hoogste een jaar (in maanden). -/
@[artikel "18" 1]
def art18_lid1_maximumMaanden : Nat := 12

/-- Art. 18 leden 2 en 3: bij strafverhoging wegens samenloop, herhaling of art. 44 ten
hoogste een jaar en vier maanden, en nooit langer. -/
@[artikel "18"]
def art18_maximumMaanden (strafverhoging : Bool) : Nat :=
  if strafverhoging then 16 else art18_lid1_maximumMaanden

/-- Art. 18 lid 3: in geen geval meer dan een jaar en vier maanden. -/
theorem art18_lid3_absoluut (v : Bool) : art18_maximumMaanden v ≤ 16 := by
  cases v <;> decide

/-- Een duur van een vrijheidsstraf, zoals de bepalingen hem noemen. -/
inductive Duur where
  | dagen (n : Nat)
  | maanden (n : Nat)
  deriving DecidableEq, Repr

/-! ## Art. 23: de geldboete -/

/-- Art. 23 lid 4: "Er zijn zes categorieën". -/
@[artikel "23" 4]
inductive Boetecategorie where
  | eerste
  | tweede
  | derde
  | vierde
  | vijfde
  | zesde
  deriving DecidableEq, Repr

/-- Het rangnummer van een categorie (1–6). -/
def Boetecategorie.nummer : Boetecategorie → Nat
  | .eerste => 1
  | .tweede => 2
  | .derde => 3
  | .vierde => 4
  | .vijfde => 5
  | .zesde => 6

/-- De categorie bij een rangnummer, als dat bestaat. -/
def Boetecategorie.vanNummer : Nat → Option Boetecategorie
  | 1 => some .eerste
  | 2 => some .tweede
  | 3 => some .derde
  | 4 => some .vierde
  | 5 => some .vijfde
  | 6 => some .zesde
  | _ => none

/-- De naast hogere categorie (art. 23 lid 7); de zesde heeft er geen. -/
def Boetecategorie.volgende : Boetecategorie → Option Boetecategorie
  | .eerste => some .tweede
  | .tweede => some .derde
  | .derde => some .vierde
  | .vierde => some .vijfde
  | .vijfde => some .zesde
  | .zesde => none

/-- Art. 23 lid 2: de geldboete is ten minste € 3. -/
@[artikel "23" 2]
def art23_lid2_minimum : Nat := 3

/-- Art. 23 lid 4: de bedragen in euro per 1 januari 2024 (geldend op de peildatum). -/
@[artikel "23" 4]
def art23_lid4_bedrag : Boetecategorie → Nat
  | .eerste => 515
  | .tweede => 5150
  | .derde => 10300
  | .vierde => 25750
  | .vijfde => 103000
  | .zesde => 1030000

/-- Art. 23 lid 4: de bedragen in de wettekst vóór de indexering per 1 januari 2024. -/
@[artikel "23" 4]
def art23_lid4_bedragVoorIndexering : Boetecategorie → Nat
  | .eerste => 335
  | .tweede => 3350
  | .derde => 6700
  | .vierde => 16750
  | .vijfde => 67000
  | .zesde => 670000

/-- Art. 23 lid 9: de "onderlinge verhouding tussen de bedragen", als veelvoud van de eerste
categorie. -/
@[artikel "23" 9]
def art23_lid9_verhouding : Boetecategorie → Nat
  | .eerste => 1
  | .tweede => 10
  | .derde => 20
  | .vierde => 50
  | .vijfde => 200
  | .zesde => 2000

/-- Art. 23 lid 9: de indexering per 1 januari 2024 houdt de verhouding in stand, en het
bedrag van de eerste categorie is een veelvoud van € 5. Hetzelfde geldt voor de bedragen
vóór de indexering. -/
theorem art23_lid9_verhoudingBehouden (c : Boetecategorie) :
    art23_lid4_bedrag c = art23_lid4_bedrag .eerste * art23_lid9_verhouding c ∧
    art23_lid4_bedragVoorIndexering c =
      art23_lid4_bedragVoorIndexering .eerste * art23_lid9_verhouding c ∧
    art23_lid4_bedrag .eerste % 5 = 0 := by
  cases c <;> decide

/-- Een hogere categorie heeft nooit een lager bedrag. -/
theorem art23_lid4_monotoon (c d : Boetecategorie) (h : c.nummer ≤ d.nummer) :
    art23_lid4_bedrag c ≤ art23_lid4_bedrag d := by
  cases c <;> cases d <;> simp_all [Boetecategorie.nummer, art23_lid4_bedrag]

/-- Art. 23 lid 4 per rangnummer. Nummer 0 is geen categorie (bedrag 0); boven de zesde blijft
het bedrag dat van de zesde, zodat de functie monotoon is. -/
@[artikel "23" 4]
def art23_lid4_bedragBijNummer (n : Nat) : Nat :=
  match Boetecategorie.vanNummer (min n 6) with
  | some c => art23_lid4_bedrag c
  | none => 0

theorem art23_lid4_bedragBijNummer_monotoon (n : Nat) :
    art23_lid4_bedragBijNummer n ≤ art23_lid4_bedragBijNummer (n + 1) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n + 6 =>
    have h1 : min (n + 6) 6 = 6 := Nat.min_eq_right (Nat.le_add_left 6 n)
    have h2 : min (n + 6 + 1) 6 = 6 := Nat.min_eq_right (Nat.le_add_left 6 (n + 1))
    simp [art23_lid4_bedragBijNummer, h1, h2]

theorem art23_lid4_bedragBijNummer_categorie (c : Boetecategorie) :
    art23_lid4_bedragBijNummer c.nummer = art23_lid4_bedrag c := by
  cases c <;> rfl

/-- Hoe een strafbepaling de geldboete bedreigt (art. 23 leden 3, 5 en 6). -/
inductive Boetebedreiging where
  /-- Lid 3: een geldboete van een bepaalde categorie. -/
  | categorie (c : Boetecategorie)
  /-- Lid 6: een geldboete zonder categorie, met een vast maximum in euro. -/
  | bedrag (euro : Nat)
  /-- Lid 5: geen geldboete gesteld. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 23 leden 5 en 6: de terugvalcategorie: de eerste voor een overtreding, de derde voor
een misdrijf. -/
@[artikel "23" 5]
def art23_lid5_categorie : Feitsoort → Boetecategorie
  | .overtreding => .eerste
  | .misdrijf => .derde

/-- Art. 23 leden 3, 5 en 6: de geldboete die voor het feit ten hoogste kan worden opgelegd
(natuurlijk persoon; zie lid 7 voor rechtspersonen). -/
@[artikel "23"]
def art23_maximum (soort : Feitsoort) : Boetebedreiging → Nat
  | .categorie c => art23_lid4_bedrag c
  | .bedrag e => max e (art23_lid4_bedrag (art23_lid5_categorie soort))
  | .geen => art23_lid4_bedrag (art23_lid5_categorie soort)

/-- Art. 23 lid 7: maximum voor een rechtspersoon als de categorie geen passende bestraffing
toelaat: de naast hogere categorie; voor de zesde categorie tien procent van de jaaromzet
(als dat meer is). -/
@[artikel "23" 7]
def art23_lid7_maximum (c : Boetecategorie) (passend : Bool) (jaaromzet : Nat) : Nat :=
  if passend then art23_lid4_bedrag c
  else match c.volgende with
    | some d => art23_lid4_bedrag d
    | none => max (art23_lid4_bedrag c) (jaaromzet / 10)

/-- Lid 7 verlaagt het maximum nooit. -/
theorem art23_lid7_nietLager (c : Boetecategorie) (p : Bool) (omzet : Nat) :
    art23_lid4_bedrag c ≤ art23_lid7_maximum c p omzet := by
  cases p
  · cases c <;> simp [art23_lid7_maximum, Boetecategorie.volgende, art23_lid4_bedrag]
    exact Nat.le_max_left _ _
  · simp [art23_lid7_maximum]

/-! ## Strafbedreigingen -/

/-- De gevangenisstraf die op een misdrijf is gesteld (art. 10 lid 1). -/
@[artikel "10" 1]
inductive Gevangenisstraf where
  /-- "Levenslange gevangenisstraf of tijdelijke van ten hoogste dertig jaren". -/
  | levenslang
  /-- Tijdelijke gevangenisstraf van ten hoogste zoveel dagen; zie `maand` en `jaar`. -/
  | tijdelijk (dagen : Nat)
  deriving DecidableEq, Repr

/-- De straf die een bepaling bedreigt: gevangenisstraf of hechtenis, en een geldboete. Gevangenisstraf komt alleen bij
misdrijven voor. -/
structure Strafbedreiging where
  hechtenis : Option Duur := none
  geldboete : Boetebedreiging := .geen
  gevangenisstraf : Option Gevangenisstraf := none
  deriving DecidableEq, Repr

/-! ### Gevangenisstraf

Een tijdelijke gevangenisstraf staat in dagen. Art. 88 stelt een maand op dertig dagen. Voor een jaar geeft de wet
geen maat; hier is het twaalf maanden, zodat jaren en maanden vergelijkbaar zijn en een derde of de helft steeds op
hele dagen uitkomt. De andere lezing, een kalenderjaar van 365 of 366 dagen, maakt een jaar vijf of zes dagen langer dan
twaalf maanden. Zie BEVINDINGEN.md. -/

/-- Art. 88: "Onder maand wordt verstaan een tijd van dertig dagen", in dagen. -/
@[artikel "88"]
def maand (n : Nat) : Nat := 30 * n

/-- Een jaar als twaalf maanden, in dagen. -/
def jaar (n : Nat) : Nat := maand (12 * n)

/-- Een duur in dagen, met de maand van art. 88. -/
@[artikel "88"]
def Duur.inDagen : Duur → Nat
  | .dagen n => n
  | .maanden n => maand n

/-- Strafbedreiging: gevangenisstraf van ten hoogste `duur` dagen of geldboete van een categorie. -/
def gevangenisOfBoete (duur : Nat) (c : Boetecategorie) : Strafbedreiging :=
  { gevangenisstraf := some (.tijdelijk duur), geldboete := .categorie c }

/-- Strafbedreiging: levenslange gevangenisstraf, tijdelijke van ten hoogste dertig jaren of geldboete van de vijfde
categorie. De wet kent levenslang alleen in deze combinatie. -/
def levenslangOfBoete : Strafbedreiging := { gevangenisstraf := some .levenslang, geldboete := .categorie .vijfde }

/-- Strafbedreiging: hechtenis van ten hoogste `duur` of geldboete van een categorie. -/
def hechtenisOfBoete (duur : Duur) (c : Boetecategorie) : Strafbedreiging :=
  { hechtenis := some duur, geldboete := .categorie c }

/-- Strafbedreiging: alleen geldboete. -/
def alleenBoete (c : Boetecategorie) : Strafbedreiging := { geldboete := .categorie c }

/-- Art. 23: de maximale geldboete bij een strafbedreiging. -/
@[artikel "23"]
def Strafbedreiging.maximumGeldboete (s : Strafbedreiging) (soort : Feitsoort) : Nat :=
  art23_maximum soort s.geldboete

/-! ## Art. 74: transactie -/

/-- Art. 74 lid 1: de officier van justitie kan voorwaarden stellen ter voorkoming van
vervolging wegens overtreding, en wegens een misdrijf waarop niet meer dan zes jaar
gevangenisstraf is gesteld. -/
@[artikel "74" 1]
def art74_lid1_mogelijk (soort : Feitsoort) (maximumGevangenisstrafJaren : Nat) : Bool :=
  match soort with
  | .overtreding => true
  | .misdrijf => decide (maximumGevangenisstrafJaren ≤ 6)

/-- Art. 74 lid 2 onder a: een geldsom van ten minste € 3 en ten hoogste het maximum van de
geldboete voor het feit. -/
@[artikel "74" 2]
def art74_lid2_a_geldsomToegestaan (geldsom maximumGeldboete : Nat) : Bool :=
  decide (3 ≤ geldsom) && decide (geldsom ≤ maximumGeldboete)

/-! ## Art. 91: toepasselijkheid van Boek 1 buiten het wetboek -/

/-- Art. 91: de bepalingen van de titels I–VIII A van Boek 1 zijn ook toepasselijk op feiten
waarop bij andere wetten of verordeningen straf is gesteld, "tenzij de wet anders bepaalt". -/
@[artikel "91"]
def art91_toepasselijk (wetBepaaltAnders : Bool) : Bool := !wetBepaaltAnders

end Wetgeving.WetboekVanStrafrecht
