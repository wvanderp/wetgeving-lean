import Bronnen.Ministeries.H01.Uitvoer
import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking
import Wetgeving.Rijk.Grondwet.H02.Ministers

/-!
# Wat de besluiten samen bewijzen

De stellingen zeggen iets over de gelezen besluiten, niet over besluiten die nog ontbreken. Waar een gat zit, noemt de stelling het gat. Vindt
iemand het ontbrekende besluit, dan mislukt het bewijs en moet de lijst met gaten korter.
-/

namespace Bronnen.Ministeries

open Wetgeving Wetgeving.Ministeries Bekendmakingen

/-- De besluiten staan op volgorde van werking, en geen besluit is bekendgemaakt voordat het was ondertekend. -/
theorem besluiten_opVolgorde :
    (besluiten.zip besluiten.tail).all (fun (a, b) => decide (a.vanaf.nr ≤ b.vanaf.nr)) = true ∧
    besluiten.all (fun b => decide (b.ondertekend.nr ≤ b.bekendgemaakt.nr) && b.ondertekend.geldig && b.vanaf.geldig) = true := by
  decide +kernel

/-! ## Vooruit: van 1818 naar nu -/

/-- Ministeries die volgens de gelezen besluiten nog zouden bestaan, maar er niet meer zijn. Bij elk ontbreekt het besluit dat het ophief of
hernoemde. -/
def zonderEinde : List Ministerie :=
  [.binnenlandseZakenOnderwijsWaterstaat, .nationaleNijverheidKolonien, .hervormdeEerediensten, .roomsKatholiekeEeredienst,
   .landbouwVisserij, .handelNijverheidScheepvaart, .waterstaatWederopbouw, .socialeZaken]

/-- De namen na het laatste besluit. Landbouw en Visserij en Defensie staan er twee keer in: zij zijn opnieuw ingesteld zonder dat een gelezen besluit
hun eerste periode beëindigde. -/
theorem standNu_namen : standNu.bestaand.map (·.ministerie) =
    [.binnenlandseZakenOnderwijsWaterstaat, .nationaleNijverheidKolonien, .buitenlandseZaken, .financien, .hervormdeEerediensten,
     .roomsKatholiekeEeredienst, .defensie, .landbouwVisserij, .handelNijverheidScheepvaart, .waterstaatWederopbouw, .algemeneZaken,
     .defensie, .landbouwVisserij, .socialeZaken, .socialeZakenWerkgelegenheid, .volksgezondheidWelzijnSport,
     .binnenlandseZakenKoninkrijksrelaties, .onderwijsCultuurWetenschap, .justitieVeiligheid, .infrastructuurWaterstaat,
     .landbouwVisserijVoedselzekerheidNatuur, .economischeZakenKlimaat] := by
  decide +kernel

/-- **De besluiten komen uit bij de ministeries van nu.** Speel je alle besluiten af, dan blijven precies de twaalf ministeries van nu over, plus
de acht waarvan het einde niet is gevonden. -/
theorem standNu_isNu (m : Ministerie) : standNu.bestaat m = (ministeriesNu.contains m || zonderEinde.contains m) := by
  have h : standNu.bestaat m = (standNu.bestaand.map (·.ministerie)).any (· == m) := by
    rw [List.any_map]; rfl
  rw [h, standNu_namen]
  cases m <;> rfl

/-- Taken die zijn blijven liggen bij een ministerie dat is opgeheven, omdat het besluit niet zegt waar zij heen gingen. -/
def zonderDrager : List Taak := [.handelEnNijverheid, .eerediensteninKolonien]

/-- Op die twee na ligt elke taak bij een ministerie dat nog bestaat, en geen taak heeft twee dragers. -/
theorem taken_bijBestaandMinisterie :
    standNu.taken.all (fun (t, d) => (match d with | .bij m => standNu.bestaat m | .los _ => true) != zonderDrager.contains t) = true ∧
    (standNu.taken.map (·.1)).Nodup := by
  decide +kernel

/-- De plekken waar een besluit een taak weghaalt bij een ander dan bij wie zij volgens de eerdere besluiten lag. Elke plek staat in
`BEVINDINGEN.md`. -/
theorem taken_breuken : standNu.breuken.map (fun b => (b.taak, b.besluit)) =
    [(.landbouw, "VermeldingEconomieArbeid1931"), (.volksgezondheid, "InstellingVolksgezondheid1971"), (.energie, "HerindelingEnergie2010"),
     (.emissieautoriteit, "HerindelingEnergie2010"), (.inburgering, "HerindelingIntegratie2012"),
     (.bedrijfsorganisatie, "HerindelingBedrijfsorganisatie2013"), (.inburgering, "HerindelingInburgering2025")] := by
  decide +kernel

/-! ## Terug: van nu naar de oorsprong -/

/-- **Hoe ver elk ministerie terug te volgen is.** Achter elk ministerie van nu staan de namen waarvan de oorsprong nog ontbreekt, en de namen waar
het spoor breekt: die waren al eens verdwenen, en hoe zij terugkwamen is niet gevonden. -/
theorem herkomst_openEinden : ministeriesNu.map (fun m => (m, (herkomst m).open_, (herkomst m).verbroken.map (·.1))) =
    [(.algemeneZaken, [], []),
     (.binnenlandseZakenKoninkrijksrelaties, [.binnenlandseZaken], []),
     (.buitenlandseZaken, [.buitenlandseZaken, .roomsKatholiekeEeredienst], []),
     (.defensie, [], [.marine]),
     (.economischeZakenKlimaat, [.landbouwNatuurbeheerVisserij], [.economischeZaken]),
     (.financien, [.financien], []),
     (.infrastructuurWaterstaat, [.verkeer, .openbareWerken], []),
     (.justitieVeiligheid, [.justitie, .hervormdeEerediensten], []),
     (.landbouwVisserijVoedselzekerheidNatuur, [.landbouwNatuurbeheerVisserij], [.economischeZaken]),
     (.onderwijsCultuurWetenschap, [.binnenlandseZaken], []),
     (.socialeZakenWerkgelegenheid, [.socialeZakenWerkgelegenheid], []),
     (.volksgezondheidWelzijnSport, [.binnenlandseZaken, .marine, .kolonien], [])] := by
  decide +kernel

/-- **Een naam die terugkomt, is niet vanzelf hetzelfde ministerie.** Economische Zaken verdween in 1940 en was er in 2010 weer. Het spoor stopt dus
bij 1940 en springt niet over het gat naar de naamswijziging van 1937. -/
theorem economischeZaken_spoorBreekt1940 :
    (herkomst .economischeZakenKlimaat).verbroken = [(.economischeZaken, VermeldingLandbouw1940.besluit.sleutel)] ∧
    VermeldingEconomischeZaken1937.besluit.veranderingen.contains (.naamswijziging .handelNijverheidScheepvaart .economischeZaken) = true ∧
    ((herkomst .economischeZakenKlimaat).stappen.map (·.van)).contains .handelNijverheidScheepvaart = false := by
  decide +kernel

/-- De tekening springt ook niet over een gat: geen pijl vertrekt bij een naam die een eerder besluit al had beëindigd. -/
theorem tekening_zonderSprong :
    (kanten.filter fun k => k.van.ministerie == .economischeZaken && k.besluit.sleutel == InstellingEconomieLandbouw2010.besluit.sleutel).map
      (fun k => (k.van.begin_.map (·.sleutel), k.van.eerderWeg.map (·.sleutel))) = [(none, some VermeldingLandbouw1940.besluit.sleutel)] ∧
    (kanten.filter fun k => k.van.ministerie == .marine && k.besluit.sleutel == SamenvoegingDefensie1959.besluit.sleutel).map
      (fun k => (k.van.begin_.map (·.sleutel), k.van.eerderWeg.map (·.sleutel))) = [(none, some InstellingDefensie1920.besluit.sleutel)] := by
  decide +kernel

/-- **De naam Economische Zaken tussen 1933 en 1940**: het ministerie heette achtereenvolgens Economische Zaken, Handel, Nijverheid en Scheepvaart, weer
Economische Zaken, en vanaf 8 mei 1940 weer Handel, Nijverheid en Scheepvaart. -/
theorem economischeZaken_1933_1940 :
    [(⟨1934, 1, 1⟩ : Datum), ⟨1936, 1, 1⟩, ⟨1938, 1, 1⟩, ⟨1940, 5, 8⟩].map
      (fun d => ((standOp d).bestaat .economischeZaken, (standOp d).bestaat .handelNijverheidScheepvaart)) =
    [(true, false), (false, true), (true, false), (false, true)] := by
  decide +kernel

/-- **Volksgezondheid is te volgen tot vóór 1918**, langs Sociale Zaken (ingesteld in 1933) en Onderwijs. De stap van 1994 steunt op een vermelding. -/
theorem volksgezondheid_totSocialeZaken1933 :
    (herkomst .volksgezondheidWelzijnSport).stappen.head? =
      some ⟨.volksgezondheidWelzijnSport, .welzijnVolksgezondheidCultuur, .naam, "VermeldingVolksgezondheid1994", ⟨1994, 8, 22⟩⟩ ∧
    (herkomst .volksgezondheidWelzijnSport).ingesteld.contains (.socialeZaken, "VermeldingSocialeZaken1933") = true ∧
    (herkomst .volksgezondheidWelzijnSport).ingesteld.contains (.onderwijsKunstenWetenschappen, "InstellingOnderwijsEnArbeid1918") = true := by
  decide +kernel

/-- **Onderwijs is te volgen tot 1918**: vier stappen terug, tot het besluit dat het van Binnenlandse Zaken afsplitste. De stap van 1994 steunt op een
vermelding in het Staatsblad; het besluit zelf ontbreekt. -/
theorem onderwijs_tot1918 : (herkomst .onderwijsCultuurWetenschap).stappen.map (fun s => (s.van, s.band, s.datum.jaar)) =
      [(.onderwijsCultuurWetenschappen, .naam, 2003), (.onderwijsWetenschappen, .naam, 1994),
       (.onderwijsKunstenWetenschappen, .naam, 1965), (.binnenlandseZaken, .afsplitsing, 1918)] ∧
    (herkomst .onderwijsCultuurWetenschap).ingesteld = [(.onderwijsKunstenWetenschappen, "InstellingOnderwijsEnArbeid1918")] ∧
    VermeldingOnderwijsCultuur1994.besluit.grondslag = .vermelding := by
  decide +kernel

/-- Het Defensie van nu is in 1959 ontstaan uit Oorlog en Marine, en uit niets anders. -/
theorem defensie_uitOorlogEnMarine : (herkomst .defensie).stappen.map (fun s => (s.van, s.band, s.besluit)) =
    [(.oorlog, .opname, "SamenvoegingDefensie1959"), (.marine, .opname, "SamenvoegingDefensie1959")] := by
  decide +kernel

/-- **Drie besluiten voor één ministerie.** Het Defensie van 1912 ging nooit in en is in 1914 ingetrokken. Dat van 1920 wachtte bijna acht jaar en
werkte vanaf 1 september 1928. In 1941 kwam Oorlog weer apart, en in 1959 volgde de samenvoeging tot het ministerie van nu. -/
theorem defensie_drieBesluiten :
    InstellingDefensie1912.besluit.werkt = false ∧
    IntrekkingDefensie1914.besluit.veranderingen = [.intrekking InstellingDefensie1912.besluit.sleutel] ∧
    InstellingDefensie1920.besluit.ondertekend = ⟨1920, 9, 27⟩ ∧
    (standOp ⟨1928, 8, 31⟩).bestaat .defensie = false ∧
    (standOp ⟨1928, 9, 1⟩).bestaat .defensie = true ∧ (standOp ⟨1928, 9, 1⟩).bestaat .oorlog = false ∧
    (standOp ⟨1941, 7, 27⟩).bestaat .oorlog = true ∧
    (standNu.bestaand.filter (·.ministerie == .defensie)).map (·.sinds) = [some ⟨1928, 9, 1⟩, some ⟨1959, 5, 19⟩] := by
  decide +kernel

/-- **Algemene Zaken is twee keer ingesteld**: in 1937, opgeheven in februari 1945, en opnieuw in 1947. -/
theorem algemeneZaken_tweeKeer :
    [(⟨1937, 7, 7⟩ : Datum), ⟨1937, 7, 8⟩, ⟨1945, 2, 22⟩, ⟨1945, 2, 23⟩, ⟨1947, 10, 12⟩, ⟨1947, 10, 13⟩].map
      (fun d => (standOp d).bestaat .algemeneZaken) = [false, true, true, false, false, true] := by
  decide +kernel

/-! ## Een taak door de tijd -/

/-- Kinderopvang ging in 2002 van Volksgezondheid naar Sociale Zaken en Werkgelegenheid, in 2007 naar Onderwijs, en in 2010 terug. -/
theorem kinderopvang_heenEnTerug :
    (standOp ⟨2007, 2, 21⟩).drager .kinderopvang = some (.bij .socialeZakenWerkgelegenheid) ∧
    (standOp ⟨2010, 10, 13⟩).drager .kinderopvang = some (.bij .onderwijsCultuurWetenschap) ∧
    (standOp ⟨2010, 10, 14⟩).drager .kinderopvang = some (.bij .socialeZakenWerkgelegenheid) := by
  decide +kernel

/-- **Achteraf is klimaatadaptatie nooit verhuisd.** Zonder het besluit van 2018 lag zij sinds 26 oktober 2017 bij Economische Zaken en Klimaat.
Dat besluit werkt terug tot diezelfde dag, dus nu geldt dat Infrastructuur en Waterstaat haar steeds heeft gehad. -/
theorem klimaatadaptatie_terugwerkend :
    (Stand.na (besluiten.filter fun b => decide (b.vanaf.nr ≤ (⟨2017, 10, 26⟩ : Datum).nr) &&
      b.sleutel != WijzigingHerindelingKlimaat2018.besluit.sleutel)).drager .klimaatadaptatie = some (.bij .economischeZakenKlimaat) ∧
    (standOp ⟨2017, 10, 26⟩).drager .klimaatadaptatie = some (.bij .infrastructuurWaterstaat) ∧
    (standOp ⟨2017, 10, 26⟩).drager .klimaatmitigatie = some (.bij .economischeZakenKlimaat) := by
  decide +kernel

/-- **De circulaire economie ligt bij een minister, niet bij een ministerie.** Op 23 februari 2026 kreeg de Minister van Klimaat en Groene Groei deze
taak, terwijl een ander besluit van die dag het gelijknamige ministerie ophief. -/
theorem circulaireEconomie_zonderMinisterie :
    HerindelingDigitaleZaken2026.besluit.vanaf = OpheffingDrieMinisteries2026.besluit.vanaf ∧
    standNu.drager .circulaireEconomie = some (.los .klimaatGroeneGroei) ∧
    standNu.bestaat .klimaatGroeneGroei = false := by
  decide +kernel

/-! ## Grondslag en bekendmaking -/

/-- Stukken van na 1983 die zelf niet zeggen dat zij op de Grondwet rusten. -/
def zonderGrondslag : List String := [HerindelingConsumentenkrediet1984.besluit.sleutel, VermeldingVolksgezondheid1994.besluit.sleutel,
  VermeldingOnderwijsCultuur1994.besluit.sleutel]

/-- Sinds 1983 rust elk gelezen besluit op artikel 44 van de Grondwet, op drie na, en daarvoor geen enkel. -/
theorem grondslag_grondwet_art44 (b : Organisatiebesluit) (h : b ∈ besluiten) :
    Grondwet.art44_lid1_grondslag b = (decide (1983 ≤ b.vanaf.jaar) && !zonderGrondslag.contains b.sleutel) := by
  have alle : besluiten.all (fun b => Grondwet.art44_lid1_grondslag b == (decide (1983 ≤ b.vanaf.jaar) && !zonderGrondslag.contains b.sleutel)) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp alle b h)

/-- **De nieuwe naam werd eerder gebruikt dan het Basiswettenbestand hem laat ingaan.** Het besluit van 2010 noemt geen datum. Volgens de regel van
artikel 10 lid 1 van de Bekendmakingswet zou "Veiligheid en Justitie" pas op 1 december 2010 ingaan, en die datum houdt het Basiswettenbestand aan. Een
ander besluit, dat al vanaf 14 oktober 2010 werkt, geeft het ministerie onder die nieuwe naam taken. -/
theorem justitie2010_naamVoorIngang_bekendmakingswet :
    NaamswijzigingJustitie2010.besluit.ingang = .nietBepaald ∧
    Bekendmakingswet.art10_lid1_inwerkingtreding NaamswijzigingJustitie2010.besluit.bekendgemaakt none = ⟨2010, 12, 1⟩ ∧
    HerindelingVeiligheid2010.besluit.vanaf = ⟨2010, 10, 14⟩ ∧
    HerindelingVeiligheid2010.besluit.veranderingen =
      [.taken [.veiligheid] [.binnenlandseZakenKoninkrijksrelaties] (.bij .veiligheidJustitie)] := by
  decide +kernel

end Bronnen.Ministeries
