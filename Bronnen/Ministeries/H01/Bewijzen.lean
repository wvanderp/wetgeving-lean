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

/-! ## Vooruit: van 1862 naar nu -/

/-- Ministeries die volgens de gelezen besluiten nog zouden bestaan, maar er niet meer zijn. Bij elk ontbreekt het besluit dat het ophief of
hernoemde. -/
def zonderEinde : List Ministerie :=
  [.landbouwNijverheidHandel, .waterstaat, .arbeid, .landbouwVisserij, .socialeZaken, .welzijnVolksgezondheidCultuur]

/-- **De besluiten komen uit bij de ministeries van nu.** Speel je alle besluiten af, dan blijven precies de twaalf ministeries van nu over, plus
de zes waarvan het einde niet is gevonden. -/
theorem standNu_isNu (m : Ministerie) : standNu.bestaat m = (ministeriesNu.contains m || zonderEinde.contains m) := by
  cases m <;> decide +kernel

/-- Geen taak ligt bij een ministerie dat is opgeheven of hernoemd, en geen taak heeft twee dragers. -/
theorem taken_bijBestaandMinisterie :
    standNu.taken.all (fun (_, d) => match d with | .bij m => standNu.bestaat m | .los _ => true) = true ∧
    (standNu.taken.map (·.1)).Nodup := by
  decide +kernel

/-- De plekken waar een besluit een taak weghaalt bij een ander dan bij wie zij volgens de eerdere besluiten lag. Elke plek staat in
`BEVINDINGEN.md`. -/
theorem taken_breuken : standNu.breuken.map (fun b => (b.taak, b.besluit)) =
    [(.volksgezondheid, "InstellingVolksgezondheid1971"), (.energie, "HerindelingEnergie2010"),
     (.emissieautoriteit, "HerindelingEnergie2010"), (.inburgering, "HerindelingIntegratie2012"),
     (.bedrijfsorganisatie, "HerindelingBedrijfsorganisatie2013"), (.inburgering, "HerindelingInburgering2025")] := by
  decide +kernel

/-! ## Terug: van nu naar de oorsprong -/

/-- **Hoe ver elk ministerie terug te volgen is.** Achter elk ministerie van nu staan de namen waarvan de oorsprong nog ontbreekt. Alleen bij
Algemene Zaken is de lijst leeg: van dat ministerie is het besluit tot instelling gelezen, en het heeft geen voorganger. -/
theorem herkomst_openEinden : ministeriesNu.map (fun m => (m, (herkomst m).open_)) =
    [(.algemeneZaken, []),
     (.binnenlandseZakenKoninkrijksrelaties, [.binnenlandseZaken]),
     (.buitenlandseZaken, [.buitenlandseZaken, .roomsKatholiekeEeredienst]),
     (.defensie, [.oorlog, .marine]),
     (.economischeZakenKlimaat, [.economischeZaken, .landbouwNatuurbeheerVisserij]),
     (.financien, [.financien]),
     (.infrastructuurWaterstaat, [.verkeerWaterstaat, .wederopbouwVolkshuisvesting]),
     (.justitieVeiligheid, [.justitie, .hervormdeEerediensten]),
     (.landbouwVisserijVoedselzekerheidNatuur, [.economischeZaken, .landbouwNatuurbeheerVisserij]),
     (.onderwijsCultuurWetenschap, [.binnenlandseZaken]),
     (.socialeZakenWerkgelegenheid, [.socialeZakenWerkgelegenheid]),
     (.volksgezondheidWelzijnSport, [.volksgezondheidWelzijnSport])] := by
  decide +kernel

/-- **Onderwijs is te volgen tot 1918**: vier stappen terug, tot het besluit dat het van Binnenlandse Zaken afsplitste. De stap van 1994 steunt op een
vermelding in het Staatsblad; het besluit zelf ontbreekt. -/
theorem onderwijs_tot1918 : (herkomst .onderwijsCultuurWetenschap).stappen.map (fun s => (s.van, s.band, s.datum.jaar)) =
      [(.onderwijsCultuurWetenschappen, .naam, 2003), (.onderwijsWetenschappen, .naam, 1994),
       (.onderwijsKunstenWetenschappen, .naam, 1965), (.binnenlandseZaken, .afsplitsing, 1918)] ∧
    (herkomst .onderwijsCultuurWetenschap).ingesteld = [(.onderwijsKunstenWetenschappen, "InstellingOnderwijsEnArbeid1918")] ∧
    VermeldingOnderwijsCultuur1994.besluit.grondslag = .vermelding := by
  decide +kernel

/-- Defensie is in 1959 ontstaan uit Oorlog en Marine, en uit niets anders. -/
theorem defensie_uitOorlogEnMarine : (herkomst .defensie).stappen.map (fun s => (s.van, s.band, s.besluit)) =
    [(.oorlog, .opname, "SamenvoegingDefensie1959"), (.marine, .opname, "SamenvoegingDefensie1959")] := by
  decide +kernel

/-- **Het eerste ministerie van Defensie heeft nooit gewerkt.** Het besluit van 1912 hief Oorlog en Marine op, maar zou ingaan op een later te
bepalen dag. In 1914 trok de Koningin het in. Wie die ingangsdatum over het hoofd ziet, laat Defensie bijna vijftig jaar te vroeg beginnen. -/
theorem defensie1912_nooitIngegaan :
    InstellingDefensie1912.besluit.werkt = false ∧
    IntrekkingDefensie1914.besluit.veranderingen = [.intrekking InstellingDefensie1912.besluit.sleutel] ∧
    (standOp ⟨1914, 1, 1⟩).bestaat .defensie = false ∧ (standOp ⟨1959, 5, 18⟩).bestaat .defensie = false ∧
    (standOp ⟨1959, 5, 19⟩).bestaat .defensie = true := by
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
def zonderGrondslag : List String := [HerindelingConsumentenkrediet1984.besluit.sleutel, VermeldingOnderwijsCultuur1994.besluit.sleutel]

/-- Sinds 1983 rust elk gelezen besluit op artikel 44 van de Grondwet, op twee na, en daarvoor geen enkel. -/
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
