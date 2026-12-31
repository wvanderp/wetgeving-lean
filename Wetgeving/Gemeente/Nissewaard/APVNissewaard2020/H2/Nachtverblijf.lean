import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Vergunning
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Lokaal
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Termijnen
import Wetgeving.Rijk.Bouwbesluit2012.H01.Logies
import Wetgeving.Gemeente.Nissewaard.KamerverhuurNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.KamerverhuurNissewaard.H01.Beleidsregels
import Wetgeving.Gemeente.Nissewaard.KamerverhuurNissewaard.H01.NadereRegels
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan
import Wetgeving.Rijk.WetBasisregistratiePersonen.H01.Algemeen
import Wetgeving.Rijk.Dienstenwet.H05.Fictie

/-!
# Hoofdstuk 2, afdeling 6 en 6A — nachtverblijf en kamerverhuur (2:35–2:37d)

Brontekst: `bron/tekst/H2.md`. De aangewezen plaatsen, nadere regels en beleidsregels voor
kamerverhuur zijn echte besluiten van het college (`Wetgeving/Gemeente/Nissewaard/KamerverhuurNissewaard`).
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020
open Wetgeving.KamerverhuurNissewaard (Gebied Verkamering)
open Wetgeving.OmgevingsplanNissewaard (LokaalDeel Activiteit)

/-- De feiten over een ruimte, "al dan niet besloten" (2:35). -/
@[artikel "2:35"]
structure Art2_35_Ruimte where
  /-- In de uitoefening van beroep of bedrijf. -/
  beroepsOfBedrijfsmatig : Bool := true
  /-- Er wordt gelegenheid gegeven tot nachtverblijf, of tot kamperen. -/
  nachtverblijf : Bool := false
  kamperen : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:35: inrichting. Beslotenheid speelt geen rol. -/
@[artikel "2:35"]
def art2_35_inrichting (r : Art2_35_Ruimte) : Bool :=
  r.beroepsOfBedrijfsmatig && (r.nachtverblijf || r.kamperen)

/-- Gebeurtenissen waarvoor APV 2:36 een kennisgeving verlangt. -/
@[artikel "2:36"]
inductive Art2_36_Gebeurtenis where
  | oprichting | overname | verplaatsing | eindeExploitatie | eindeFeitelijkeLeiding

/-- APV 2:36: schriftelijk aan de burgemeester, "binnen drie dagen daarna" (met de Algemene
termijnenwet). Alleen voor een inrichting volgens 2:35. -/
@[artikel "2:36"]
def art2_36_nageleefd (r : Art2_35_Ruimte) (_ : Art2_36_Gebeurtenis) (gebeurtenis : Dag)
    (schriftelijkeKennisgeving : Option Dag) : Prop :=
  art2_35_inrichting r = true →
    schriftelijkeKennisgeving.any (binnenTermijn gebeurtenis · (.dagen 3)) = true

instance (r : Art2_35_Ruimte) (g : Art2_36_Gebeurtenis) (d : Dag) (k : Option Dag) :
    Decidable (art2_36_nageleefd r g d k) := by
  unfold art2_36_nageleefd; infer_instance

/-- Na de overname van een hotel op vrijdag 9 februari 2024 is dinsdag 13 februari op tijd en woensdag
niet. Wie niet beroepsmatig logies geeft, hoeft niets te melden. -/
example :
    let overname := (⟨2024, 2, 9⟩ : Datum).nr
    let hotel : Art2_35_Ruimte := { nachtverblijf := true }
    art2_36_nageleefd hotel .overname overname (some (⟨2024, 2, 13⟩ : Datum).nr) ∧
    ¬ art2_36_nageleefd hotel .overname overname (some (⟨2024, 2, 14⟩ : Datum).nr) ∧
    art2_36_nageleefd { hotel with beroepsOfBedrijfsmatig := false } .overname overname none := by
  decide +kernel

/-- APV 2:36a: de gast of kampeerder in een inrichting (2:35) verstrekt de exploitant of feitelijk
leidinggevende alle gegevens naar waarheid. -/
@[artikel "2:36a"]
def art2_36a_nageleefd (r : Art2_35_Ruimte) (naam woonplaats aankomst vertrek naarWaarheid : Prop) :
    Prop :=
  art2_35_inrichting r = true → naam ∧ woonplaats ∧ aankomst ∧ vertrek ∧ naarWaarheid

/-! ## 2:37a Begripsbepalingen -/

/-- APV 2:37a b: alleenstaande of ten minste twee personen met een gemeenschappelijke huishouding. -/
@[artikel "2:37a"]
def art2_37a_huishouden (personen : Nat) (gemeenschappelijk : Prop) : Prop :=
  personen = 1 ∨ (2 ≤ personen ∧ gemeenschappelijk)

/-- De feiten over een pand waarin kamers worden verhuurd (2:37a onder a). -/
@[artikel "2:37a"]
structure Art2_37a_Pand where
  bouwsel : H1.Bouwsel
  /-- Bedrijfsmatig of in een omvang alsof zij bedrijfsmatig was (feitelijke beoordeling). -/
  bedrijfsmatigeVerhuur : Bool
  /-- De kamers worden of kunnen apart als hoofdverblijf worden bewoond door personen die niet in het
  verband van een huishouden (onder b) leven. -/
  apartHoofdverblijfBuitenHuishouden : Bool
  /-- De gebruiksfuncties en kamers, voor de begrippen van het Bouwbesluit. -/
  verhuur : Wetgeving.Bouwbesluit2012.Verhuurgebouw

/-- APV 2:37a a: kamerverhuurbedrijf. Een gebouw volgens APV 1:1, en geen logiesgebouw of
logiesverblijf volgens het Bouwbesluit 2012 (laatste tekst vóór de intrekking op 1 januari 2024). -/
@[artikel "2:37a"]
def art2_37a_kamerverhuurbedrijf (p : Art2_37a_Pand) : Prop :=
  H1.art1_1_gebouw p.bouwsel ∧ p.bedrijfsmatigeVerhuur = true ∧
    Wetgeving.Bouwbesluit2012.art1_1_valtOnderLogies p.verhuur = false ∧
    p.apartHoofdverblijfBuitenHuishouden = true

instance : DecidablePred art2_37a_kamerverhuurbedrijf := fun p => by
  unfold art2_37a_kamerverhuurbedrijf; infer_instance

/-- Een studentenhuis. -/
@[artikel "2:37a"]
def art2_37a_voorbeeld : Art2_37a_Pand where
  bouwsel := H1.voorbeeldSchuur
  bedrijfsmatigeVerhuur := true
  apartHoofdverblijfBuitenHuishouden := true
  verhuur := { functies := [.woon], functieKamer := .woon }

/-- Het Bouwbesluit beslist: het studentenhuis is een kamerverhuurbedrijf. Met twee logieskamers in
hetzelfde pand is het dat niet meer, ook niet voor de gewone kamers. -/
theorem art2_37a_tweeLogieskamers : art2_37a_kamerverhuurbedrijf art2_37a_voorbeeld ∧
    ¬ art2_37a_kamerverhuurbedrijf { art2_37a_voorbeeld with
      verhuur := { functies := [.woon, .logies], functieKamer := .woon, logiesverblijven := 2 } } := by
  decide

/-! ## 2:37b Exploitatie kamerverhuurbedrijf -/

/-- De verhuurder van kamers in de eigen woning (lid 4 onder b). `Adres` is een sleutel. -/
@[artikel "2:37b"]
structure Art2_37b_EigenWoning (Adres : Type) where
  woning : Adres
  /-- Aantal bewoners per onzelfstandige woonruimte. -/
  personenPerRuimte : List Nat
  /-- Percentage van de beschikbare oppervlakte dat de verhuurder zelf gebruikt. -/
  aandeelEigenGebruik : Nat
  /-- Het recht van de verhuurder op de woning, en zijn aandeel daarin in procenten. -/
  recht : Wetgeving.BurgerlijkWetboek.Recht
  aandeelJuridisch : Nat := 100
  /-- Economische eigendom is geen begrip van het Burgerlijk Wetboek; het aandeel is een feit. -/
  aandeelEconomisch : Nat := 100
  woontZelfInWoning : Bool
  /-- De persoonslijst van de verhuurder in de basisregistratie personen en het adres daarop. -/
  persoonslijst : Wetgeving.WetBasisregistratiePersonen.Persoonslijststatus
  ingeschrevenAdres : Adres
  voorzieningenGedeeld : Bool

variable {Adres : Type} [DecidableEq Adres]

/-- APV 2:37b lid 4 b, eerste streepje: volledig juridisch en economisch eigenaar. Een
appartementseigenaar telt mee (interpretatie); een huurder of erfpachter niet. -/
def Art2_37b_EigenWoning.volledigEigenaar (w : Art2_37b_EigenWoning Adres) : Bool :=
  (w.recht == .eigendom || w.recht == .appartementsrecht) && w.aandeelJuridisch == 100 &&
    w.aandeelEconomisch == 100

/-- APV 2:37b lid 4 b, tweede streepje: ingezetene volgens de Wet basisregistratie personen, op het
adres van de woning. -/
def Art2_37b_EigenWoning.ingeschreven (w : Art2_37b_EigenWoning Adres) : Bool :=
  Wetgeving.WetBasisregistratiePersonen.art1_1_f_ingezetene w.persoonslijst &&
    w.ingeschrevenAdres == w.woning

/-- APV 2:37b lid 4 b: de cumulatieve voorwaarden voor verhuur in de eigen woning. -/
@[artikel "2:37b" 4]
def art2_37b_lid4b_vrij (w : Art2_37b_EigenWoning Adres) : Bool :=
  decide (w.personenPerRuimte.length ≤ 2) && w.personenPerRuimte.all (· ≤ 1) &&
    decide (50 ≤ w.aandeelEigenGebruik) && w.volledigEigenaar && w.woontZelfInWoning &&
    w.ingeschreven && w.voorzieningenGedeeld

/-- Een hospita met twee kamers heeft geen vergunning nodig; als huurder, of ingeschreven op een ander
adres, wel. -/
example :
    let w : Art2_37b_EigenWoning Nat :=
      { woning := 1, personenPerRuimte := [1, 1], aandeelEigenGebruik := 60, recht := .eigendom,
        woontZelfInWoning := true, persoonslijst := { adresInNederlandseGemeente := true },
        ingeschrevenAdres := 1, voorzieningenGedeeld := true }
    art2_37b_lid4b_vrij w = true ∧ art2_37b_lid4b_vrij { w with recht := .huur } = false ∧
    art2_37b_lid4b_vrij { w with ingeschrevenAdres := 2 } = false := by decide

/-- APV 2:37b leden 1 en 4: vergunningplicht op aangewezen plaatsen, met beide vrijstellingen.
`gebieden`: de aangewezen gebieden waarin het pand volgens de kaarten ligt. Of een woonvorm een
seniorencomplex, zorginstelling of iets gelijksoortigs is dat volgens zijn doel wordt gebruikt
(lid 4 a), is een feitelijke beoordeling. -/
@[artikel "2:37b"]
def art2_37b_verboden (pand : Art2_37a_Pand) (gebieden : List Gebied) (op : Datum)
    (vergunning doelmatigGebruikteBijzondereWoonvorm : Bool)
    (eigenWoning : Option (Art2_37b_EigenWoning Adres)) : Prop :=
  overtreding (art2_37a_kamerverhuurbedrijf pand ∧
      Wetgeving.KamerverhuurNissewaard.aangewezen gebieden op = true)
    (vergunning = true ∨ doelmatigGebruikteBijzondereWoonvorm = true ∨
      eigenWoning.any art2_37b_lid4b_vrij = true)

instance (p : Art2_37a_Pand) (g : List Gebied) (op : Datum) (v b : Bool)
    (e : Option (Art2_37b_EigenWoning Adres)) : Decidable (art2_37b_verboden p g op v b e) := by
  unfold art2_37b_verboden; infer_instance

/-- De aanwijzingsbesluiten beslissen: een studentenhuis zonder vergunning is op 9 februari 2024 in het
Sterrenkwartier verboden, buiten de aangewezen gebieden niet, en in De Akkers pas vanaf 13 november
2021. -/
example :
    let verboden (g : List Gebied) (op : Datum) :=
      art2_37b_verboden (Adres := Nat) art2_37a_voorbeeld g op false false none
    verboden [.sterrenkwartier] voorbeelddag ∧ ¬ verboden [] voorbeelddag ∧
    ¬ verboden [.deAkkers] ⟨2021, 11, 12⟩ ∧ verboden [.deAkkers] ⟨2021, 11, 13⟩ := by decide

/-- APV 2:37b lid 2: de vergunningaanvraag voldoet aan de nadere regels van het college (2022). -/
@[artikel "2:37b" 2]
def art2_37b_lid2_nageleefd (a : Wetgeving.KamerverhuurNissewaard.Aanvraag) : Bool :=
  Wetgeving.KamerverhuurNissewaard.art1_voldoet a

/-- APV 2:37b lid 3: verplichte weigering door het college. Onder a is een oordeel van het college;
de beleidsregels van 2022 zeggen wanneer het in ieder geval ontoelaatbaar is, behoudens de
hardheidsclausule. Onder b: strijd met het omgevingsplan. -/
@[artikel "2:37b" 3]
def art2_37b_lid3_moetWeigeren {L : Type} (overigOordeelOntoelaatbaar : Prop) (v : Verkamering)
    (hardheidsclausule : Bool) (d : LokaalDeel L) (op : Datum) (plaats : L) (a : Activiteit) : Prop :=
  overigOordeelOntoelaatbaar ∨
    Wetgeving.KamerverhuurNissewaard.art3_art8_ontoelaatbaar v hardheidsclausule = true ∨
    Wetgeving.OmgevingsplanNissewaard.strijdMetOmgevingsplan d op.nr plaats
      { a with gebruik := .kamerverhuurbedrijf } = true

/-- De beleidsregels beslissen: vier bewoners op 80 m² is geen reden om te weigeren, vijf wel. -/
theorem art2_37b_lid3_vijfBewoners :
    let weiger (n : Nat) := art2_37b_lid3_moetWeigeren False
      { Wetgeving.KamerverhuurNissewaard.voorbeeldVerkamering with bewoners := n } false
      ({} : LokaalDeel Unit) voorbeelddag ()
      { gebruik := .kamerverhuurbedrijf, feiten := { plaats := .bouwwerk } }
    ¬ weiger 4 ∧ weiger 5 := by
  unfold art2_37b_lid3_moetWeigeren
  refine ⟨?_, .inr (.inl (by decide))⟩
  rintro (h | h | h)
  · exact h
  · exact absurd h (by decide)
  · exact absurd h (by decide +kernel)

/-- APV 2:37b lid 5: geen positieve fictieve beschikking bij de vergunning van lid 1. -/
@[artikel "2:37b" 5]
def art2_37b_lid5_lexSilentioPositivo : Wetgeving.Dienstenwet.Regeling := .nietVanToepassing

/-- APV 2:37c: aanvullende intrekkingsgronden naast 1:6. Of 1:6 intrekking toelaat, beslist dat
artikel zelf; de twee andere gronden zijn oordelen van het college. -/
@[artikel "2:37c"]
def art2_37c_kanIntrekken {P B : Type} (v : H1.Vergunning P B) (f : H1.Art1_6_Feiten B) (nu : Dag)
    (ontoelaatbareWoonOfLeefsituatie ontoelaatbareAantastingOrde : Prop) : Prop :=
  H1.art1_6_intrekbaar v f nu ∨ ontoelaatbareWoonOfLeefsituatie ∨ ontoelaatbareAantastingOrde

/-- 1:6 beslist: op verzoek van de houder kan de vergunning altijd worden ingetrokken; is er geen
grond van 1:6, dan alleen om de woon- en leefsituatie of de openbare orde. -/
theorem art2_37c_volgt_1_6 {P B : Type} (v : H1.Vergunning P B) (f : H1.Art1_6_Feiten B) (nu : Dag)
    (hs : isOmgevingsvergunning v.grondslag v.planologisch = false) :
    (f.verzoekHouder → art2_37c_kanIntrekken v f nu False False) ∧
    (¬ H1.Art1_6_Grond v f nu → ¬ art2_37c_kanIntrekken v f nu False False) :=
  ⟨fun h => .inl (H1.art1_6_lid1e_verzoek_volstaat v f nu hs h),
   fun h g => g.elim (fun g => h g.2) (·.elim id id)⟩

/-! ## 2:37d Overgangsbepaling -/

/-- Afdeling 6A staat voor het eerst in versie 3 van de APV (CVDR639813/3), geldend van
17 juli 2021. -/
@[artikel "2:37d"]
def art2_37d_inwerkingtreding : Datum := ⟨2021, 7, 17⟩

/-- APV 2:37d: wie bij de inwerkingtreding een kamerverhuurbedrijf (2:37a) exploiteerde, vraagt binnen
vier maanden een vergunning aan. -/
@[artikel "2:37d"]
def art2_37d_nageleefd (pand : Art2_37a_Pand) (geexploiteerdBijInwerkingtreding : Bool)
    (aanvraag : Option Dag) : Prop :=
  art2_37a_kamerverhuurbedrijf pand → geexploiteerdBijInwerkingtreding = true →
    aanvraag.any (binnenTermijn art2_37d_inwerkingtreding.nr · (.maanden 4)) = true

instance (p : Art2_37a_Pand) (b : Bool) (a : Option Dag) : Decidable (art2_37d_nageleefd p b a) := by
  unfold art2_37d_nageleefd; infer_instance

/-- Voor een bestaand studentenhuis was 17 november 2021 op tijd en 18 november niet. -/
example :
    art2_37d_nageleefd art2_37a_voorbeeld true (some (⟨2021, 11, 17⟩ : Datum).nr) ∧
    ¬ art2_37d_nageleefd art2_37a_voorbeeld true (some (⟨2021, 11, 18⟩ : Datum).nr) := by
  decide +kernel

/-- De laatste dag was woensdag 17 november 2021. De Algemene termijnenwet geldt niet voor termijnen
van meer dan drie maanden. -/
example : laatsteDag art2_37d_inwerkingtreding.nr (.maanden 4) = some (⟨2021, 11, 17⟩ : Datum).nr := by
  decide +kernel

/-- **Bevinding.** De Akkers en Vriesland zijn pas op 13 november 2021 aangewezen, vier dagen voor het
einde van de overgangstermijn. 2:37d kent voor later aangewezen plaatsen geen eigen termijn. -/
theorem art2_37d_besluitII_vlakVoorEinde :
    Wetgeving.KamerverhuurNissewaard.besluitII_looptijd.van.nr + 4 =
      (⟨2021, 11, 17⟩ : Datum).nr := by decide +kernel

end Wetgeving.APVNissewaard2020.H2
