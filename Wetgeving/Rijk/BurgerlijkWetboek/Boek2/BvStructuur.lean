import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStructuur

/-!
# Burgerlijk Wetboek Boek 2, titel 5 afdeling 6 en 7: de grote bv (art. 2:262–2:276)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Het structuurregime van de bv volgt dat van de nv (`Boek2/Structuurregime.lean` en `Boek2/NvStructuur.lean`). Waar de tekst gelijk is, krijgt die definitie er een artikelnummer bij; dit bestand bevat de verschillen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wanneer het regime geldt (art. 2:262–2:267) -/

-- Art. 2:262 en 2:263 lid 1, 2, 4 en 5 luiden als art. 2:152 en 2:153 lid 1, 2, 4 en 5.
attribute [artikel "2:262"] Concern.afhankelijkVan Concern.afhankelijke
attribute [artikel "2:263" 1] opgaafOpTijd verslagmeldingen
attribute [artikel "2:263" 2, artikel "2:263" 5] Structuurstand.groot
attribute [artikel "2:263" 4] nieuwGrensbedrag
-- Art. 2:263 lid 3 kent dezelfde vier vrijstellingen als art. 2:153 lid 3. Die voor de dochter van een Europese vennootschap of coöperatie noemt het niet; zie `Vrijstellingsmoeder`.
attribute [artikel "2:263" 3] Structuurvrijstelling.geldt
-- Art. 2:264 lid 1–3 en 7 luiden als art. 2:154 lid 1–3 en 7; art. 2:264 lid 4 en 5 als art. 2:154 lid 4 en 5.
attribute [artikel "2:264" 1, artikel "2:264" 2] Structuuropgaaf.regimeGeldt
attribute [artikel "2:264" 3] Structuuropgaaf.statutenOpTijd
attribute [artikel "2:264" 4] Regimekeuze.genomen
attribute [artikel "2:264" 7] art2_154_lid7_neergelegd
-- Art. 2:265, 2:265a, 2:266 en 2:267 luiden als art. 2:155, 2:155a, 2:156 en 2:157.
attribute [artikel "2:265" 1, artikel "2:265" 2, artikel "2:265" 3, artikel "2:265a" 1] Structuureigenaar.verzwakt
attribute [artikel "2:265a" 2] Familielid.gelijkgesteld
attribute [artikel "2:266"] artikelenNaOntheffing
attribute [artikel "2:267" 1] vrijwilligRegimeGeldt
attribute [artikel "2:264" 1, artikel "2:265" 1, artikel "2:265a" 1, artikel "2:267" 1, artikel "2:267" 2] regimesterkte

/-- De moeder van een grote vennootschap die daardoor geen opgaaf hoeft te doen (art. 2:153 lid 3 en 2:263 lid 3 onder a). -/
@[artikel "2:263" 3, artikel "2:153" 3]
inductive Vrijstellingsmoeder where
  /-- Een nv, bv, coöperatie of onderlinge waarop het structuurregime van toepassing is. -/
  | structuurrechtspersoon
  /-- Een Europese vennootschap of Europese coöperatie met het structuurregime in haar statuten. -/
  | europeseVennootschapMetRegime
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:153 lid 3 en 2:263 lid 3: de dochter van deze moeder is vrijgesteld. -/
@[artikel "2:263" 3, artikel "2:153" 3]
def Vrijstellingsmoeder.steltVrij (m : Vrijstellingsmoeder) (dochterIsBv : Bool) : Bool := match m with
  | .structuurrechtspersoon => true
  | .europeseVennootschapMetRegime => !dochterIsBv
  | .andere => false

/-- **Een SE met commissarissen volgens Nederlands model maakt haar dochter-nv vrij, maar haar dochter-bv niet.** Art. 2:263 noemt de Europese vormen niet; een reden geeft de tekst niet. -/
theorem art2_263_europees (b : Bool) : Vrijstellingsmoeder.europeseVennootschapMetRegime.steltVrij false = true ∧ Vrijstellingsmoeder.europeseVennootschapMetRegime.steltVrij true = false ∧ Vrijstellingsmoeder.structuurrechtspersoon.steltVrij b = true ∧ Vrijstellingsmoeder.andere.steltVrij b = false := by cases b <;> decide

/-- Art. 2:264 lid 6: deze persoon kan de ondernemingskamer vragen de statuten vast te stellen. Een houder kan het als hij een onderwerp op de agenda van een bv kan zetten: met een honderdste van het kapitaal (art. 2:224a). -/
@[artikel "2:264" 6]
def Statutenverzoeker.bevoegdBv : Statutenverzoeker → Bool
  | .houder a => a.genoegBv
  | v => v.bevoegd

/-- Art. 2:264 lid 5: (het voorstel kwam binnen twaalf maanden, de ondernemingskamer kan de statuten vaststellen op dit verzoek). -/
@[artikel "2:264" 5]
def Regimekeuze.statutenBv (k : Regimekeuze) (verzoek : Option Statutenverzoeker) : Bool × Bool := ((k.statuten none).1, !k.statutenGewijzigd && verzoek.any (·.bevoegdBv))

/-- **Eén procent van een grote bv kan de rechter de statuten laten schrijven, bij een nv is drie procent nodig.** De ondernemingsraad kan het bij geen van beide vragen. -/
theorem art2_264_eenProcent : let d := Datum.nr ⟨2026, 5, 1⟩; let k : Regimekeuze := { stemming := { voor := 51, uitgebracht := 100 }, besloten := d, statutenvoorstel := some (Datum.nr ⟨2027, 5, 1⟩) }; let h (n : Nat) : Statutenverzoeker := .houder { kapitaal := n, geplaatst := 1000, ontvangen := d }
    k.statutenBv (some (h 10)) = (true, true) ∧ k.statuten (some (h 10)) = (true, false) ∧ k.statutenBv (some (h 9)) = (true, false) ∧ k.statutenBv (some .ondernemingsraad) = (true, false) ∧ k.statutenBv (some .vertegenwoordigerBestuurOfRaad) = (true, true) ∧ k.statutenBv none = (true, false) ∧
    ({ k with statutenGewijzigd := true } : Regimekeuze).statutenBv (some (h 10)) = (true, false) ∧ ({ k with statutenvoorstel := some (Datum.nr ⟨2027, 5, 2⟩) } : Regimekeuze).statutenBv none = (false, false) ∧ k.genomen true = true ∧ art2_154_lid7_neergelegd true false = false := by decide +kernel

/-- **Een bv wordt in drie jaar een structuur-bv**: genoeg vermogen, een verplichte ondernemingsraad en honderd mensen. Is de moeder een buitenlands concern, dan blijven de aandeelhouders de directie kiezen, en een familie met alle aandelen ook. -/
theorem art2_264_drieJaar : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }; let d := Datum.nr ⟨2026, 1, 1⟩
    Structuurstand.groot { vermogen := 100, raden := [.wet], werknemersInNederland := 100 } 100 = true ∧ Structuurstand.groot { vermogen := 100, raden := [.wet], werknemersInNederland := 99 } 100 = false ∧ o.regimeGeldt (Datum.nr ⟨2023, 6, 30⟩) = false ∧ o.regimeGeldt (Datum.nr ⟨2023, 7, 1⟩) = true ∧
    regimesterkte (some o) [] .anders none d = .volledig ∧ regimesterkte (some o) [] (.buitenlandsConcern 50 100 40 100) none d = .verzwakt ∧ regimesterkte (some o) [] (.mensen 100 100) none d = .verzwakt ∧ regimesterkte (some o) [] (.mensen 100 100) (some true) d = .volledig ∧ regimesterkte none [] .anders (some false) d = .verzwakt ∧
    regimesterkte (some o) [.samenwerking 2 50 100] .anders none d = .geen ∧ Familielid.echtgenootOfPartner.gelijkgesteld = true ∧ (voorbeeldAfhankelijk.afhankelijke true [3] 1).contains 3 = true ∧ StemrechtVoorTelling.statutairStemloosBv.teltMee "262" = true ∧
    artikelenNaOntheffing ["2:268", "2:274"] ["2:274"] true true false true = ["2:268"] ∧ opgaafOpTijd d none = false ∧ verslagmeldingen true false false = [.datumOpgaaf] ∧ nieuwGrensbedrag 16000000 0 16000000 1000 1100 d = 18000000 ∧ o.statutenOpTijd (some (Datum.nr ⟨2023, 7, 2⟩)) = false ∧ vrijwilligRegimeGeldt true [] d = false := by decide +kernel

/-! ## Commissarissen (art. 2:268–2:271a) -/

-- Art. 2:268 lid 2, 3, 6–8 en 10–12 luiden als art. 2:158 lid 2, 3, 6–8 en 10–12; lid 1 staat bij art. 2:274a.
attribute [artikel "2:268" 2] raadVoltallig
attribute [artikel "2:268" 3] art2_158_lid3_profiel
attribute [artikel "2:268" 6] art2_158_versterkt
attribute [artikel "2:268" 6, artikel "2:268" 7] VersterkteAanbeveling.opVoordracht
attribute [artikel "2:268" 7] VersterkteAanbeveling.verzoekOntvankelijk
attribute [artikel "2:268" 8] art2_158_lid8_procedure
attribute [artikel "2:268" 9] VoordrachtStructuur.afgewezen VoordrachtStructuur.tweedeVergaderingMogelijk
attribute [artikel "2:268" 10] art2_158_lid10_commissie
attribute [artikel "2:268" 11] art2_158_lid11_hoe
attribute [artikel "2:268" 12] art2_158_lid12_magAfwijken

/-- Art. 2:268 lid 4, 5 en 9: wie de voorgedragen kandidaat benoemt; `none`: niemand. Zoals art. 2:158, maar het standpunt van de ondernemingsraad hoeft niet te worden afgewacht: de voordracht moet alleen gelijktijdig aan hem en de vergadering bekend zijn. -/
@[artikel "2:268" 4, artikel "2:268" 5, artikel "2:268" 9]
def VoordrachtStructuur.benoemdDoorBv (v : VoordrachtStructuur) (gelijktijdigBekend : Bool) : Option BenoemerCommissaris := if gelijktijdigBekend then ({ v with raad := { eigenRaad := false } } : VoordrachtStructuur).benoemdDoor else none

/-- **Bij een nv moet de ondernemingsraad zijn mening kunnen geven voordat de vergadering over een commissaris stemt; bij een bv hoeft hij het alleen te horen.** Blijven de aandeelhouders thuis, dan benoemt de raad ook hier zelf. -/
theorem art2_268_ondernemingsraad : let v : VoordrachtStructuur := { raad := { eigenRaad := true }, voorBenoeming := { voor := 26, uitgebracht := 50 }, tegenVoordracht := { voor := 0, uitgebracht := 50 } }
    v.benoemdDoorBv true = some .algemeneVergadering ∧ v.benoemdDoor = none ∧ v.benoemdDoorBv false = none ∧ ({ v with voorBenoeming := { voor := 1, uitgebracht := 50 } } : VoordrachtStructuur).benoemdDoorBv true = some .raadVanCommissarissen ∧
    ({ v with tegenVoordracht := { voor := 40, uitgebracht := 50, kapitaalVoor := 40, geplaatst := 100 } } : VoordrachtStructuur).benoemdDoorBv true = none ∧ ({ v with tegenVoordracht := { voor := 40, uitgebracht := 50, kapitaalVoor := 33, geplaatst := 100 } } : VoordrachtStructuur).tweedeVergaderingMogelijk = true ∧
    ({ v with gemotiveerd := false } : VoordrachtStructuur).benoemdDoorBv true = none ∧ ({ v with vacatureGemeld := false } : VoordrachtStructuur).benoemdDoorBv true = none ∧ art2_158_versterkt 8 = 2 ∧ raadVoltallig 2 = false ∧ art2_158_lid12_magAfwijken 9 1 true true = false ∧ art2_158_lid3_profiel true true false = false ∧
    art2_158_lid8_procedure true = (true, false, false) ∧ art2_158_lid11_hoe true = .gezamenlijk ∧ art2_158_lid10_commissie 0 3 none 0 = false ∧ VersterkteAanbeveling.opVoordracht { overlegBegonnen := 0, bezwaar := some .ongeschikt } = true := by decide +kernel

-- Art. 2:269, 2:270, 2:271 en 2:271a luiden als art. 2:159, 2:160, 2:161 en 2:161a.
attribute [artikel "2:269" 1] art2_159_benoemer
attribute [artikel "2:269" 2] art2_159_lid2_ingelicht
attribute [artikel "2:269" 3] art2_159_lid3_versterkt
attribute [artikel "2:270"] Commissarisband.kanCommissaris
attribute [artikel "2:271" 1] aftredenUiterlijk
attribute [artikel "2:271" 2] ontslagCommissarisMogelijk
attribute [artikel "2:271" 3] schorsingCommissarisWerkt
attribute [artikel "2:271a" 1, artikel "2:271a" 2, artikel "2:271a" 3] Wantrouwensbesluit.ontslaatRaad
attribute [artikel "2:271a" 3, artikel "2:271a" 4] volgendeStapNaWantrouwen

/-- **De aandeelhouders van een structuur-bv kunnen hun commissarissen alleen allemaal tegelijk wegsturen**, met een derde van het kapitaal en dertig dagen nadat de ondernemingsraad het hoorde. Een vakbondsman van het eigen bedrijf kan geen commissaris zijn. -/
theorem art2_271a_allemaal : let v := Datum.nr ⟨2026, 9, 30⟩; let w : Wantrouwensbesluit := { stemming := { voor := 60, uitgebracht := 100, kapitaalVoor := 34, geplaatst := 100 }, raadIngelicht := some (v - 30), vergadering := v }
    w.ontslaatRaad = true ∧ ({ w with raadIngelicht := some (v - 29) } : Wantrouwensbesluit).ontslaatRaad = false ∧ art2_254_mag .algemeneVergadering .algemeneVergadering true true true = false ∧ volgendeStapNaWantrouwen false false = .verzoekOndernemingskamer ∧ Commissarisband.vakbondVanDitBedrijf.kanCommissaris = false ∧
    art2_159_benoemer 0 false = .algemeneVergadering ∧ art2_159_benoemer 0 true = .ondernemingskamer ∧ art2_159_lid2_ingelicht true false = false ∧ art2_159_lid3_versterkt 3 = 1 ∧ aftredenUiterlijk (Datum.nr ⟨2022, 5, 10⟩) false 0 [] = some (Datum.nr ⟨2026, 5, 10⟩) ∧ ontslagCommissarisMogelijk .ondernemingsraad .verwaarlozing = true ∧
    schorsingCommissarisWerkt true true v none (v + 60) = false ∧ schorsingCommissarisWerkt true true v (some (v, .ondernemingsraad)) (v + 60) = false := by decide +kernel

/-! ## Bestuur benoemen en grote besluiten (art. 2:272–2:274a) -/

-- Art. 2:272 en 2:274a lid 2 luiden als art. 2:162 en 2:164a lid 2; art. 2:268 lid 1 en 2:274a lid 1 als art. 2:158 lid 1 en 2:164a lid 1.
attribute [artikel "2:272", artikel "2:274a" 2] art2_162_geldig
attribute [artikel "2:268" 1, artikel "2:274a" 1] art2_164a_toezicht
attribute [artikel "2:274a" 3, artikel "2:274a" 4] goedkeuringNietUitvoerenden
attribute [artikel "2:274" 2] zonderGoedkeuring

/-- Art. 2:274 lid 1: goedkeuring van de raad van commissarissen is nodig. De lijst is die van art. 2:164 lid 1, maar onder c staan alleen "schuldbrieven onderscheidenlijk certificaten", geen aandelen. Onder b staat "certificaten op naam van aandelen"; andere mag een bv niet uitgeven (art. 2:202). -/
@[artikel "2:274" 1]
def Structuurbesluit.goedkeuringNodigBv (vermogen : Nat) (b : Structuurbesluit) : Bool := b != .notering .aandelen && b.goedkeuringNodig true vermogen

/-- **Een bv die haar aandelen laat noteren, hoeft dat volgens de letter niet aan de commissarissen te vragen, een nv wel.** Voor certificaten is het bij allebei nodig. -/
theorem art2_274_notering (k : Nat) : (Structuurbesluit.notering .aandelen).goedkeuringNodigBv k = false ∧ (Structuurbesluit.notering .aandelen).goedkeuringNodig true k = true ∧
    (Structuurbesluit.notering .certificaten).goedkeuringNodigBv k = true ∧ (Structuurbesluit.notering .schuldbrieven).goedkeuringNodigBv k = true := by simp [Structuurbesluit.goedkeuringNodigBv, Structuurbesluit.goedkeuringNodig]

/-- **De commissarissen van een grote bv kiezen de directie en keuren een investering van een kwart van het vermogen goed.** Vergeet het bestuur het te vragen, dan is de bv toch gebonden. Bij één bestuur beslist de meerderheid van de niet uitvoerende bestuurders. -/
theorem art2_274_kwart (k : Nat) : (Structuurbesluit.investering k).goedkeuringNodigBv (4 * k) = true ∧ (Structuurbesluit.investering k).goedkeuringNodigBv (4 * k + 1) = false ∧ Structuurbesluit.certificaten.goedkeuringNodigBv k = true ∧ Structuurbesluit.kapitaalvermindering.goedkeuringNodigBv k = true ∧ Structuurbesluit.anders.goedkeuringNodigBv k = false ∧
    (art2_92b_certificaat true false).1 = false ∧ zonderGoedkeuring true false true = (false, true) ∧ art2_162_geldig .volledig false true false false = true ∧ art2_162_geldig .verzwakt false true false false = false ∧ art2_162_geldig .volledig true false false false = false ∧ art2_164a_toezicht none (some 3) = true ∧ art2_164a_toezicht (some 2) none = false ∧
    goedkeuringNietUitvoerenden true false 2 4 = false ∧ goedkeuringNietUitvoerenden true false 3 4 = true ∧ goedkeuringNietUitvoerenden true true 4 4 = false := by
  simp [Structuurbesluit.goedkeuringNodigBv, Structuurbesluit.goedkeuringNodig, art2_92b_certificaat, zonderGoedkeuring, art2_162_geldig, art2_164a_toezicht, raadVoltallig, goedkeuringNietUitvoerenden]

/-! ## Vrouwen en mannen (art. 2:276) -/

-- Art. 2:276 luidt als art. 2:166.
attribute [artikel "2:276" 1, artikel "2:276" 2, artikel "2:276" 3, artikel "2:276" 4, artikel "2:276" 5] Zetelbeleid.voldoet

/-- **Een grote bv buiten de beurs heeft altijd zelf een streefcijfer voor haar raad nodig.** Het quotum van art. 2:142b, dat haar daarvan zou vrijstellen, geldt alleen op een gereglementeerde markt (art. 2:187). -/
theorem art2_276_streefcijfer (n : Notering) (h : n.beurs = false) : let g : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let e := Datum.nr ⟨2025, 12, 31⟩; let z : Zetelbeleid := { streefcijfers := [.bestuur, .leidinggevenden], verslagAanSer := some (Datum.nr ⟨2026, 10, 31⟩) }
    z.voldoet [g, g] (AanvullendNvArtikel.zetelverdeling.geldtVoorBv n) e = false ∧ z.voldoet [g, g] (AanvullendNvArtikel.zetelverdeling.geldtVoorBv .gereglementeerdeMarkt) e = true ∧ z.voldoet [⟨1, 1, 1⟩] false e = true := by
  cases n <;> simp [Notering.beurs] at h <;> decide +kernel

end Wetgeving.BurgerlijkWetboek
