import Basis.Verwijzing
import Wetgeving.Rijk.RegelingAanwijzingConsumentenvuurwerk.H01.Aanwijzing

/-!
# Vuurwerkbesluit, hoofdstuk 1: begrippen, reikwijdte en algemene verboden

Bron: BWBR0013360, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0013360/2026-08-01>

Uitgewerkt: art. 1.1.1 (vuurwerk, consumentenvuurwerk, professioneel vuurwerk, fop- en
schertsvuurwerk, bedrijfsmatig), 1.1.2a, 1.1.3 lid 1 en 2, 1.2.2 lid 3 en 8 en 1.2.7. Art. 1.1.5, 1.2.4 en 1.2.5 lid 2
staan in hoofdstuk 2. De overige artikelen regelen handel, melding en administratie.
-/

namespace Wetgeving.Vuurwerkbesluit

open Wetgeving.RegelingAanwijzingConsumentenvuurwerk

/-! ## Begrippen (art. 1.1.1) -/

/-- Een pyrotechnisch artikel met de feiten die het besluit gebruikt. -/
structure PyrotechnischArtikel where
  /-- Art. 1A.1.3: de categorie die de fabrikant heeft bepaald. -/
  categorie : Categorie
  /-- De samenstelling en uitvoering, voor de aanwijzing volgens de ministeriële regeling;
  `none` als het artikel tot geen enkele soort van de bijlagen behoort. -/
  samenstelling : Option Vuurwerk := none
  /-- Art. 1.1.3 lid 2: een artikel van categorie P1 of P2 dat als vuurwerk wordt gebruikt of
  kennelijk daarvoor is bestemd. Bij een niet ingedeeld artikel: het is een artikel ter vermaak
  (art. 1.1.1), zoals illegaal vuurwerk zonder categorie. -/
  alsVuurwerkGebruikt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1.1 lid 1: "vuurwerk: pyrotechnische artikelen ter vermaak". Dat zijn F1–F4 en ook een
artikel ter vermaak dat niet is ingedeeld: de omschrijving stelt indeling niet als eis. Met
art. 1.1.3 lid 2: het besluit geldt ook voor P1 en P2 die als vuurwerk worden gebruikt. -/
@[artikel "1.1.1" 1]
def art1_1_1_vuurwerk (a : PyrotechnischArtikel) : Bool :=
  art1A_1_3_lid3_a_vuurwerk a.categorie ||
    ((a.categorie == .p1 || a.categorie == .p2 || a.categorie == .nietIngedeeld) &&
      a.alsVuurwerkGebruikt)

/-- **Art. 2.1.1**: bij regeling van de Minister is het vuurwerk aangewezen als vuurwerk dat ter
beschikking mag worden gesteld voor particulier gebruik. Dat is de Regeling aanwijzing
consumentenvuurwerk. De categorie van de samenstelling moet die van het artikel zijn. -/
@[artikel "2.1.1"]
def art2_1_1_aangewezen (a : PyrotechnischArtikel) : Bool :=
  a.samenstelling.any fun v => v.samenstel.categorie == a.categorie && art2_aangewezen v

/-- Art. 2.1.1 met art. 3 van de regeling: aangewezen als fop- en schertsvuurwerk. -/
@[artikel "2.1.1"]
def art2_1_1_aangewezenAlsFopEnScherts (a : PyrotechnischArtikel) : Bool :=
  a.samenstelling.any fun v => v.samenstel.categorie == a.categorie && art3_fopEnScherts v

/-- Art. 1.1.1 lid 1: "consumentenvuurwerk": categorie F1 of F2 en aangewezen. -/
@[artikel "1.1.1" 1]
def art1_1_1_consumentenvuurwerk (a : PyrotechnischArtikel) : Bool :=
  (a.categorie == .f1 || a.categorie == .f2) && art2_1_1_aangewezen a

/-- Art. 1.1.1 lid 1: "professioneel vuurwerk": categorie F4 of F3, en F2 dat niet is
aangewezen. -/
@[artikel "1.1.1" 1]
def art1_1_1_professioneelVuurwerk (a : PyrotechnischArtikel) : Bool :=
  a.categorie == .f4 || a.categorie == .f3 || (a.categorie == .f2 && !art2_1_1_aangewezen a)

/-- Art. 1.1.1 lid 1: "fop- en schertsvuurwerk": categorie F1, en ander vuurwerk dat als zodanig
is aangewezen (art. 3 van de regeling: ook Bengaalse fakkels en sterretjes van F2). -/
@[artikel "1.1.1" 1]
def art1_1_1_fopEnScherts (a : PyrotechnischArtikel) : Bool :=
  a.categorie == .f1 || art2_1_1_aangewezenAlsFopEnScherts a

/-- Wat als fop- en schertsvuurwerk is aangewezen, is het ook. Omgekeerd niet: alle F1 is fop- en schertsvuurwerk, ook
zonder aanwijzing. -/
theorem art2_1_1_fopEnScherts (a : PyrotechnischArtikel) (h : art2_1_1_aangewezenAlsFopEnScherts a = true) :
    art1_1_1_fopEnScherts a = true := by simp [art1_1_1_fopEnScherts, h]

/-- Art. 1.2.2 lid 8: voor de leden 1–3 is ook professioneel vuurwerk: P1/P2 dat als vuurwerk
wordt gebruikt, en niet ingedeelde artikelen. -/
@[artikel "1.2.2" 8]
def art1_2_2_lid8_professioneel (a : PyrotechnischArtikel) : Bool :=
  art1_1_1_professioneelVuurwerk a ||
    ((a.categorie == .p1 || a.categorie == .p2) && a.alsVuurwerkGebruikt) ||
    a.categorie == .nietIngedeeld

/-- Aangewezen vuurwerk is altijd consumentenvuurwerk: de aanwijzing kent alleen F1 en F2. -/
theorem art2_1_1_aangewezen_consumentenvuurwerk (a : PyrotechnischArtikel)
    (h : art2_1_1_aangewezen a = true) : art1_1_1_consumentenvuurwerk a = true := by
  have h' := h
  unfold art2_1_1_aangewezen at h'
  cases hs : a.samenstelling with
  | none => simp [hs] at h'
  | some v =>
    simp [hs] at h'
    have hc := art2_aangewezen_f1OfF2 v h'.2
    rw [h'.1] at hc
    simp [art1_1_1_consumentenvuurwerk, h, hc]

/-- Consumentenvuurwerk en professioneel vuurwerk sluiten elkaar uit. -/
theorem art1_1_1_consumentNietProfessioneel (a : PyrotechnischArtikel)
    (h : art1_1_1_consumentenvuurwerk a = true) : art1_1_1_professioneelVuurwerk a = false := by
  simp only [art1_1_1_consumentenvuurwerk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨h | h, h2⟩ <;> simp [art1_1_1_professioneelVuurwerk, h, h2]

/-! ## Reikwijdte -/

/-- Art. 1.1.3 lid 1: vuurwerk waarop het besluit niet van toepassing is. -/
@[artikel "1.1.3" 1]
inductive Art1_1_3_Uitzondering where
  /-- a: in beslag genomen en in beheer bij de overheid. -/
  | inBeslagGenomen
  /-- b: krijgsmacht, politie of brandweer, voor instructie. -/
  | instructie
  /-- c: internationaal zee- of luchtvervoer zonder lossen of met rechtstreekse overlading. -/
  | doorvoer
  /-- d: vuurwerk met regels in het Warenwetbesluit Speelgoed 2011. -/
  | speelgoed
  /-- e: eigen gebruik door de fabrikant, goedgekeurd door de Minister. -/
  | fabrikantEigenGebruik
  deriving DecidableEq, Repr

/-- Art. 1.1.3: het besluit is van toepassing op vuurwerk en pyrotechnische artikelen voor
theatergebruik. -/
@[artikel "1.1.3"]
def art1_1_3_vanToepassing (a : PyrotechnischArtikel) (u : Option Art1_1_3_Uitzondering) : Bool :=
  (art1_1_1_vuurwerk a || art1A_1_3_lid3_b_theatergebruik a.categorie) && u.isNone

/-! ## Personen (art. 1.1.1 en 1.1.2a) -/

/-- Art. 1.1.2a: wie persoon met gespecialiseerde kennis is. -/
@[artikel "1.1.2a"]
inductive Art1_1_2a_Persoon where
  | omgevingsvergunningF4OfTheater
  | toepassingsvergunning
  | politie
  | brandweer
  | onderzoeksinstelling
  | krijgsmacht
  /-- Lid 2: aangewezen in een andere lidstaat van de EU. -/
  | andereLidstaat
  deriving DecidableEq, Repr

/-- Degene die het vuurwerk gebruikt. -/
structure Gebruiker where
  /-- Art. 1.1.1: in de uitoefening van een beroep of bedrijf of tegen vergoeding. -/
  bedrijfsmatig : Bool := false
  gespecialiseerd : Option Art1_1_2a_Persoon := none
  /-- Art. 1.1.5: een instelling die bedrijfsmatig en uitsluitend voor onderzoek vuurwerk tot
  ontbranding brengt. -/
  onderzoeksinstelling : Bool := false
  /-- Art. 3B.1 lid 1: houder van een toepassingsvergunning. -/
  toepassingsvergunning : Bool := false
  /-- Art. 1.1.1 lid 1: ontheffinghouder (art. 9.2.2.1a lid 4 Wet milieubeheer), of een ontbrander die hij heeft
  aangewezen (lid 5 onder e). -/
  ontheffing : Bool := false
  deriving DecidableEq, Repr

/-! ## Algemene verboden die een particulier in de openbare ruimte raken -/

/-- Art. 1.2.2 lid 3: verboden om zonder gespecialiseerde kennis professioneel vuurwerk of
theaterartikelen op te slaan, voorhanden te hebben of tot ontbranding te brengen. -/
@[artikel "1.2.2" 3]
def art1_2_2_lid3_verboden (a : PyrotechnischArtikel) (g : Gebruiker) : Bool :=
  (art1_2_2_lid8_professioneel a || art1A_1_3_lid3_b_theatergebruik a.categorie) &&
    g.gespecialiseerd.isNone

/-- Art. 1.2.7: verboden voor wie anders dan beroepshalve vuurwerk ontsteekt om iets te doen of
na te laten waarvan hij weet of had kunnen vermoeden dat het gevaar voor mens of milieu kan
geven (open norm). -/
@[artikel "1.2.7"]
def art1_2_7_verboden (a : PyrotechnischArtikel) (g : Gebruiker) (ontbranding gevaar : Bool) :
    Bool :=
  (art1_1_1_vuurwerk a || art1A_1_3_lid3_b_theatergebruik a.categorie) &&
    !g.bedrijfsmatig && ontbranding && gevaar

/-- Vuurwerk van F1 is altijd fop- en schertsvuurwerk en nooit professioneel, ook als het niet aan de regeling van de Minister
voldoet: voor F1 vraagt art. 1.1.1 geen aanwijzing. -/
theorem art1_1_1_f1 (a : PyrotechnischArtikel) (h : a.categorie = .f1) :
    art1_1_1_vuurwerk a = true ∧ art1_1_1_fopEnScherts a = true ∧ art1_2_2_lid8_professioneel a = false := by
  simp [art1_1_1_vuurwerk, art1A_1_3_lid3_a_vuurwerk, art1_1_1_fopEnScherts, art1_2_2_lid8_professioneel,
    art1_1_1_professioneelVuurwerk, h]

end Wetgeving.Vuurwerkbesluit
