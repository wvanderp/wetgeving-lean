import Wetgeving.Rijk.Vuurwerkbesluit.H02.Aanduiding
import Wetgeving.Rijk.Vuurwerkbesluit.Samenhang.Vuurwerkverbod
import Wetgeving.Rijk.WetMilieubeheer.Samenhang.Vuurwerkverbod
import Wetgeving.Rijk.BesluitVervoerGevaarlijkeStoffen.H01.Vrijstellingen

/-!
# Scenario: een doos kindervuurwerk op eerste kerstdag

Op 25 december 2026 staat er een doos "Crazy Pyro Box" van Lesli op tafel, met zestig stuks fonteintjes en knettervuurwerk. Sinds
1 augustus 2026 geldt het vuurwerkverbod. Mag een gewoon gezin deze doos hebben, meenemen in de auto en afsteken? Hoe oud moet
een kind zijn om de doos te krijgen? En wat als er F2 op had gestaan?

De doos bestaat echt; de gegevens komen van foto's van de verpakking. Het gezin is verzonnen. Het scenario loopt door de Wet
milieubeheer (art. 9.2.2.1a), het Vuurwerkbesluit (art. 1.2.4, 1.2.5, 2.1.3, 2.3.3–2.3.7 en 3B.1), de Regeling aanwijzing
consumentenvuurwerk (bijlage II), het Besluit vervoer gevaarlijke stoffen (art. 4) en de Wet op de economische delicten
(art. 1a).

Niet van de doos te lezen, en dus aangenomen of opengelaten:
* het gewicht per stuk: de doos noemt alleen het totaal, "NEC ca. 142,40 gr";
* de soort: "fountain" is hier een fontein voor buitenshuis, "crackling" zijn knetterpellets;
* de gebruiksaanwijzing: de doos verwijst naar die op elk product.
-/

namespace Wetgeving.Vuurwerkbesluit.Scenarios.DoosCrazyPyroBox

open RegelingAanwijzingConsumentenvuurwerk (Soort Gewicht mg gram maximumgewicht)

/-! ## De feiten op de doos -/

/-- De twaalf soorten op de achterkant: naam, aantal en soort volgens bijlage II. -/
def inhoud : List (String × Nat × Soort) := [
  ("Fabulouz", 1, .fonteinBuitenshuis), ("Flowerz", 1, .fonteinBuitenshuis), ("Blasterz", 1, .fonteinBuitenshuis),
  ("Dragon Eggz", 12, .knetterpellets), ("Happiez", 4, .fonteinBuitenshuis), ("Blitz", 1, .fonteinBuitenshuis),
  ("Shinerz", 1, .fonteinBuitenshuis), ("Pearlz", 1, .fonteinBuitenshuis), ("Discoz", 1, .fonteinBuitenshuis),
  ("Bombz", 12, .knetterpellets), ("Silverz", 18, .fonteinBuitenshuis), ("Spitterz", 7, .fonteinBuitenshuis)]

/-- De veertien registratienummers op de zijkant. -/
def nummers : List Registratienummer :=
  List.replicate 7 ⟨1008, .f1, 69249475⟩ ++ [⟨1008, .f1, 69261012⟩, ⟨1008, .f1, 69261012⟩, ⟨1008, .f1, 69258922⟩,
    ⟨1008, .f1, 69247681⟩, ⟨2806, .f1, 7975⟩, ⟨2806, .f1, 7975⟩, ⟨1008, .f1, 69255697⟩]

/-- De tekst op de doos. Of er bij elk product een goede gebruiksaanwijzing zit, is de vraag `aanwijzingBijProduct`. -/
def etiket (aanwijzingBijProduct : Bool) : Etiket where
  geschiktVoorParticulier := true
  effect := true
  fabrikant := true
  fabrikantInEU := true
  naamEnArtikelnummer := true
  registratienummers := nummers
  partijnummer := true
  minimumleeftijd := some 12
  categorie := some .f1
  nemMilligram := some 142400
  gebruiksaanwijzing := aanwijzingBijProduct
  uitsluitendBuitenshuis := true
  afstandMeter := some 1
  nederlandsEnLeesbaar := true

/-- Eén stuk uit de doos, van een bepaalde soort, categorie en gewicht. -/
def stuk (s : Soort) (c : Categorie) (gewicht : Gewicht) : PyrotechnischArtikel where
  categorie := c
  samenstelling := some ⟨.enkel (.los { soort := s, categorie := c, gewicht := gewicht }), {}⟩

/-- Iemand geeft een stuk cadeau aan een kind. -/
def cadeau (a : PyrotechnischArtikel) (leeftijd : Nat) (m : Moment) : Verkoop where
  artikel := a
  moment := m
  gewichtGram := 143
  leeftijd := leeftijd
  bedrijfsmatig := false
  inVerkoopruimte := false

/-! ## Klopt de doos? -/

/-- Er zitten zestig stuks in. Zouden die elk het maximum van bijlage II bevatten, dan was er 342 gram kruit; op de doos staat
142,4 gram. Dat past dus, maar bewijst niet dat elk stuk apart onder zijn maximum blijft. -/
theorem inhoud_past :
    (inhoud.map (·.2.1)).sum = 60 ∧
    (inhoud.map fun x => x.2.1 * maximumgewicht x.2.2 .f1 .andere).sum = gram 342 ∧ mg 142400 ≤ gram 342 := by
  decide

/-- Een stuk is als fop- en schertsvuurwerk aangewezen zolang het niet te zwaar is: 7,5 gram voor een fontein, 3 gram voor
knettervuurwerk. -/
theorem aanwijzing (w : Gewicht) :
    art2_1_1_aangewezenAlsFopEnScherts (stuk .fonteinBuitenshuis .f1 w) = decide (w ≤ mg 7500) ∧
    art2_1_1_aangewezenAlsFopEnScherts (stuk .knetterpellets .f1 w) = decide (w ≤ gram 3) := by
  constructor <;>
    (simp [art2_1_1_aangewezenAlsFopEnScherts, stuk, RegelingAanwijzingConsumentenvuurwerk.Samenstel.categorie,
      RegelingAanwijzingConsumentenvuurwerk.Geheel.categorie, RegelingAanwijzingConsumentenvuurwerk.art3_fopEnScherts,
      RegelingAanwijzingConsumentenvuurwerk.Soort.bijlage, RegelingAanwijzingConsumentenvuurwerk.Artikel.voldoetAanRij,
      RegelingAanwijzingConsumentenvuurwerk.Soort.categorieen, RegelingAanwijzingConsumentenvuurwerk.Soort.basis,
      RegelingAanwijzingConsumentenvuurwerk.Soort.knalladingVerboden, RegelingAanwijzingConsumentenvuurwerk.overigeEisen,
      maximumgewicht]; rfl)

/-- Op de doos staat alles wat art. 2.1.3 vraagt, als bij elk product ook een gebruiksaanwijzing zit. Alle veertien nummers zeggen F1,
net als de doos zelf. Voor vuurwerk van F2 zou dezelfde tekst niet kloppen. -/
theorem doos_etiket (aanwijzingBijProduct : Bool) :
    art2_1_3_voorzien (etiket aanwijzingBijProduct) .f1 true = aanwijzingBijProduct ∧
    art2_1_3_voorzien (etiket aanwijzingBijProduct) .f2 true = false := by
  cases aanwijzingBijProduct <;> decide

/-! ## Wat mag het gezin? -/

/-- **De uitkomst**, voor elk stuk van F1, van welke soort en welk gewicht ook, en op elk moment `m` van het jaar:

1. hebben en gebruiken is geen strafbaar feit, en het Vuurwerkbesluit verbiedt het hebben en vervoeren niet;
2. afsteken mag, ook vandaag, zolang je niemand in gevaar brengt (art. 1.2.7);
3. lees je art. 3B.1 letterlijk, dan mag afsteken toch niet zonder vergunning. Dat is een fout in het besluit. -/
theorem uitkomst (s : Soort) (w : Gewicht) (m : Moment) (publiek opzet : Bool) :
    let a := stuk s .f1 w
    WetMilieubeheer.art9_2_2_1a_lid1_feit a.categorie (art2_1_1_aangewezen a) false false opzet = none ∧
    art1_2_4_consumentVerboden a m 143 publiek false = false ∧ art1_2_5_lid2_verboden a none = false ∧
    afsteken_verboden { artikel := a, moment := m } = false ∧
    afsteken_verboden { artikel := a, moment := m } .letterlijk = true := by
  intro a
  have hc : a.categorie = .f1 := rfl
  have ⟨hv, hf, _⟩ := art1_1_1_f1 a hc
  refine ⟨?_, by simp [art1_2_4_consumentVerboden, hf], by simp [art1_2_5_lid2_verboden, hf], ?_, ?_⟩
  · simp [WetMilieubeheer.art9_2_2_1a_lid1_feit, WetMilieubeheer.art9_2_2_1a_lid1_verboden,
      WetMilieubeheer.art9_2_2_1a_verbodenCategorie, hc]
  · simp [burger_alleenF1 a m hv, hc]
  · simp [afsteken_verboden, art1_1_3_vanToepassing, hv, (art3B_1_burger a m hv).1]

/-- Een kind van 12 mag de fonteintjes en het knettervuurwerk krijgen, een kind van 11 niet. Ook cadeau geven telt. Dit geldt voor
stukken die onder het maximum van bijlage II blijven, hier 2 gram. -/
theorem leeftijd :
    [Soort.fonteinBuitenshuis, .knetterpellets].all (fun s =>
      !verkoop_verboden (cadeau (stuk s .f1 (gram 2)) 12 ⟨12, 25, 720⟩) &&
        verkoop_verboden (cadeau (stuk s .f1 (gram 2)) 11 ⟨12, 25, 720⟩)) = true := by
  decide

/-- De doos mag mee in de auto voor eigen gebruik, zonder de regels voor gevaarlijke stoffen, als hij goed is ingepakt en je er voorzichtig
mee bent. De grens is 25 kilo per auto. De doos is niet gewogen, dus het gewicht in gram is hier open. -/
theorem vervoer (gewichtGram : Nat) :
    BesluitVervoerGevaarlijkeStoffen.art4_lid4_toegestaan
      (.h_vuurwerk (stuk .fonteinBuitenshuis .f1 (gram 2)) true gewichtGram) true true =
        decide (gewichtGram ≤ 25000) := by
  have h : art2_1_1_aangewezenAlsFopEnScherts (stuk .fonteinBuitenshuis .f1 (gram 2)) = true := by decide
  simp [BesluitVervoerGevaarlijkeStoffen.art4_lid4_toegestaan, BesluitVervoerGevaarlijkeStoffen.art4_lid1_toegestaan, h]

/-! ## De tegenproef -/

/-- Had er F2 op gestaan, dan was alles omgedraaid, op elk moment van het jaar en dus ook met oud en nieuw: afsteken is dan verboden,
en wie de doos met opzet heeft, pleegt een misdrijf. -/
theorem alsHetF2Was (s : Soort) (w : Gewicht) (m : Moment) :
    let a := stuk s .f2 w
    WetMilieubeheer.art9_2_2_1a_lid1_feit a.categorie (art2_1_1_aangewezen a) false false true = some .misdrijf ∧
    afsteken_verboden { artikel := a, moment := m } = true := by
  intro a
  have hc : a.categorie = .f2 := rfl
  have hv : art1_1_1_vuurwerk a = true := by simp [art1_1_1_vuurwerk, art1A_1_3_lid3_a_vuurwerk, hc]
  refine ⟨?_, by simp [burger_alleenF1 a m hv, hc]⟩
  simp [WetMilieubeheer.art9_2_2_1a_strafbaar, WetMilieubeheer.art9_2_2_1a_lid1_verboden,
    WetMilieubeheer.art9_2_2_1a_verbodenCategorie, hc]

end Wetgeving.Vuurwerkbesluit.Scenarios.DoosCrazyPyroBox
