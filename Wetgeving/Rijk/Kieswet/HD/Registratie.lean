import Wetgeving.Rijk.Kieswet.HB.Kiesrecht
import Wetgeving.Rijk.Kieswet.HC.Termijnen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.VoorlopigeVoorziening

/-!
# Kieswet, hoofdstuk D: de registratie van de kiesgerechtigdheid

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Met de verwante regels van art. Pa 3, Y 5a,
Y 6 en Y 31–Y 33a. De termijnen staan in `HC/Termijnen.lean`. Het tijdstip van de beslissing (art. D 7
lid 1) staat in een algemene maatregel van bestuur en ontbreekt.
-/

namespace Wetgeving.Kieswet

/-- Wie de registratie bijhoudt. -/
inductive Registratie (G : Type) where
  /-- Art. D 1: burgemeester en wethouders van de woongemeente, ambtshalve. -/
  | woongemeente (g : G)
  /-- Art. D 2: burgemeester en wethouders van 's-Gravenhage, op aanvraag. -/
  | denHaag
  deriving DecidableEq, Repr

/-- Art. D 1 en D 2: in welke registratie iemand hoort. Een openbaar lichaam geldt als gemeente (art. Ya 3). -/
@[artikel "D 1", artikel "D 2", artikel "Ya 3" 1]
def art_D1_D2_registratie {G : Type} : Woonplaats G → Registratie G
  | .gemeente g | .openbaarLichaam g => .woongemeente g
  | .arubaCuracaoSintMaarten | .elders => .denHaag

/-- Art. D 2, Pa 3 en Y 5a: voor welke verkiezingen de Haagse registratie dient, en welk kiesrecht daarbij telt. Voor
andere organen kan wie buiten Nederland woont niet stemmen. -/
@[artikel "D 2", artikel "Pa 3", artikel "Y 5a"]
def art_D2_terecht {G : Type} (orgaan : Vertegenwoordiging) (p : Persoon G) (d : Peildagen) : Bool :=
  !p.woonplaats.inNederland && match orgaan with
    | .tweedeKamer => art_B1_kiesgerechtigd p d
    | .kiescollegeNietIngezetenen => art_Pa2_kiesgerechtigd p d
    | .europeesParlement => p.nederlander && art_Y3_kiesgerechtigd p d
    | _ => false

/-- Wie voor het kiescollege in de Haagse registratie hoort, hoort er ook in voor de Tweede Kamer, en andersom. -/
theorem art_D2_kiescollegeGelijkTweedeKamer {G : Type} (p : Persoon G) (d : Peildagen) :
    art_D2_terecht .kiescollegeNietIngezetenen p d = art_D2_terecht .tweedeKamer p d := by
  simp only [art_D2_terecht, art_Pa2_kiesgerechtigd, art_B1_kiesgerechtigd]
  cases p.woonplaats.inNederland <;> simp

/-- Art. D 3 lid 1: een aanvraag wordt behandeld vanaf zeventien jaar. -/
@[artikel "D 3" 1]
def art_D3_lid1_inBehandeling (geboren aanvraag : Datum) : Bool := Datum.leeftijdBereikt geboren aanvraag 17

/-- Art. D 6 lid 1: waarom een registratie wijzigt, naast de rectificatie van art. 16 AVG. -/
@[artikel "D 6" 1]
inductive Wijzigingsgrond where
  /-- Onder a: de ingezetene staat niet als kiezer geregistreerd en vraagt erom. -/
  | nietGeregistreerd
  /-- Art. Ya 3a: de inwoner van een openbaar lichaam staat niet op de juiste wijze geregistreerd. -/
  | nietJuistGeregistreerd
  /-- Lid 2: ambtshalve, na een wijziging in de basisregistratie personen. -/
  | wijzigingBrp
  /-- Lid 3: ambtshalve, omdat iemand niet geregistreerd hoort te zijn. -/
  | hoortNietGeregistreerd
  deriving DecidableEq, Repr

/-- Art. D 6 en Ya 3a: welke grond bij welke registratie hoort. -/
@[artikel "D 6", artikel "Ya 3a"]
def art_D6_mogelijk {G : Type} (r : Registratie G) (openbaarLichaam aanvraag : Bool) :
    Wijzigingsgrond → Bool
  | .nietGeregistreerd => (match r with | .woongemeente _ => true | _ => false) && aanvraag
  | .nietJuistGeregistreerd => openbaarLichaam && aanvraag
  | .wijzigingBrp | .hoortNietGeregistreerd => match r with | .denHaag => true | _ => false

/-! ## Art. D 8: de rechtsbescherming -/

/-- Art. D 8 lid 1: titel 8.3 Awb geldt niet, dus er is geen voorlopige voorziening tegen deze besluiten. De
artikelen G 5, I 7, K 8, L 11, M 4, Q 6, S 5, X 9, Y 32 en Y 33 verklaren dit van overeenkomstige toepassing. -/
@[artikel "D 8" 1]
def art_D8_lid1_voorlopigeVoorziening (h : Option Awb.Hoofdzaak) (v : Awb.Verzoeker) (spoed : Bool)
    (besluitVolgensKieswet : Bool) : Bool :=
  !besluitVolgensKieswet && Awb.art8_81_kanTreffen h v spoed

/-- Art. D 8 lid 2: het griffierecht wordt binnen twee weken betaald, of binnen de kortere gestelde termijn. -/
@[artikel "D 8" 2]
def art_D8_lid2_betaaltermijn (gesteld : Option Nat) : Nat := min (weken 2) (gesteld.getD (weken 2))

/-- Korter dan de termijn van art. 8:41 lid 5 Awb. -/
theorem art_D8_lid2_korter (gesteld : Option Nat) :
    art_D8_lid2_betaaltermijn gesteld < Awb.art8_41_lid5_betaaltermijn := by
  unfold art_D8_lid2_betaaltermijn Awb.art8_41_lid5_betaaltermijn weken; omega

/-! ## Art. Y 31–Y 33a: burgers van andere lidstaten bij het Europees Parlement -/

/-- Art. Y 32 lid 2: wat bij het verzoek hoort. -/
@[artikel "Y 32" 2]
structure VerzoekY32 where
  adresEnLaatsteRegistratie : Bool
  kopieIdentiteitsbewijs : Bool
  verklaringNietUitgesloten : Bool
  verklaringAlleenInNederland : Bool
  deriving DecidableEq, Repr

/-- Art. Y 32 lid 1, 2, 3 en 7: registratie volgt op een volledig en tijdig verzoek van een kiesgerechtigde, tenzij de
andere lidstaat meldt dat hij daar is uitgesloten. -/
@[artikel "Y 32"]
def art_Y32_registreren {G : Type} (p : Persoon G) (d : Peildagen) (v : Verkiezingsdagen) (z : VerzoekY32)
    (ontvangen : Dag) (berichtUitgesloten : Bool) : Bool :=
  !p.nederlander && art_Y3_kiesgerechtigd p d && z.adresEnLaatsteRegistratie && z.kopieIdentiteitsbewijs &&
    z.verklaringNietUitgesloten && z.verklaringAlleenInNederland && art_Y32_lid3_verzoek.opTijd v ontvangen &&
    !berichtUitgesloten

/-- Art. Y 32 lid 6: beslissen uiterlijk op de zevende dag na ontvangst. -/
@[artikel "Y 32" 6]
def art_Y32_lid6_beslistermijn (ontvangen : Dag) : Dag := art_Z12_verschuif (ontvangen + 7)

/-- Art. Y 33 en Y 33a: wanneer die registratie eindigt. -/
@[artikel "Y 33", artikel "Y 33a"]
def art_Y33_schrappen (geenIngezeteneMeer opVerzoek hoortNietGeregistreerd nederlanderGeworden : Bool) : Bool :=
  geenIngezeteneMeer || opVerzoek || hoortNietGeregistreerd || nederlanderGeworden

/-- Art. Y 6 lid 1 en 3: een Nederlander in een andere lidstaat verklaart dat hij niet ook daar stemt; meldt die staat dat
hij daar geregistreerd is, dan volgt afwijzing of verwijdering. -/
@[artikel "Y 6"]
def art_Y6_registreren (woontInAndereLidstaat verklaring berichtDaarGeregistreerd : Bool) : Bool :=
  !woontInAndereLidstaat || (verklaring && !berichtDaarGeregistreerd)

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- Van dinsdag 8 september heeft de gemeente tot dinsdag 15 september 2026 om over de registratie te beslissen. -/
theorem art_Y32_eenWeek : art_Y32_lid6_beslistermijn (Datum.nr ⟨2026, 9, 8⟩) = Datum.nr ⟨2026, 9, 15⟩ := by decide

/-- De registratie van een burger van een andere lidstaat blijft staan zolang hij hier woont, er niet vanaf wil, terecht is geregistreerd en geen Nederlander wordt. -/
theorem art_Y33_blijft (a b c d : Bool) : art_Y33_schrappen a b c d = false ↔ a = false ∧ b = false ∧ c = false ∧ d = false := by cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Twee keer stemmen voor Europa wordt aan twee kanten voorkomen**: de Nederlander in een andere lidstaat verklaart het, en die staat kan het melden. Wie buiten de Unie woont, hoeft niets te verklaren. -/
theorem art_Y6_elkeEis (v b : Bool) : (art_Y6_registreren true v b = true ↔ v = true ∧ b = false) ∧ art_Y6_registreren false v b = true := by cases v <;> cases b <;> decide

/-- Vanaf de zeventiende verjaardag, en geen dag eerder. -/
theorem art_D3_zeventien : art_D3_lid1_inBehandeling ⟨2009, 3, 16⟩ ⟨2026, 3, 16⟩ = true ∧ art_D3_lid1_inBehandeling ⟨2009, 3, 16⟩ ⟨2026, 3, 15⟩ = false := by decide

/-- **Een burger van een andere lidstaat die buiten Nederland woont, stemt niet via Den Haag.** Een Nederlander wel. -/
theorem art_D2_alleenNederlanders : let p : Persoon Nat := { voorbeeldJarig with woonplaats := .elders }
    art_D2_terecht .europeesParlement p peildagen2022 = true ∧ art_D2_terecht .europeesParlement { p with nederlander := false } peildagen2022 = false ∧
      art_D2_terecht .gemeenteraad p peildagen2022 = false := by decide

/-- Alleen de inwoner van een openbaar lichaam kan een onjuiste registratie laten wijzigen, en alleen op aanvraag. -/
theorem art_D6_openbaarLichaam (g : Nat) (o a : Bool) : art_D6_mogelijk (.woongemeente g) o a .nietJuistGeregistreerd = (o && a) ∧ art_D6_mogelijk (.woongemeente g) o a .nietGeregistreerd = a := by
  cases o <;> cases a <;> exact ⟨rfl, rfl⟩

/-- **Tegen een besluit volgens de Kieswet helpt spoed niet.** Er is geen voorlopige voorziening, hoe dringend ook. -/
theorem art_D8_geenSpoed (h : Option Awb.Hoofdzaak) (v : Awb.Verzoeker) (s : Bool) : art_D8_lid1_voorlopigeVoorziening h v s true = false ∧
    art_D8_lid1_voorlopigeVoorziening h v s false = Awb.art8_81_kanTreffen h v s := ⟨rfl, by simp [art_D8_lid1_voorlopigeVoorziening]⟩

/-- Een verzoek van een burger van een andere lidstaat slaagt als het compleet is, en niet als zijn eigen staat meldt dat hij is uitgesloten of als één stuk ontbreekt. -/
theorem art_Y32_elkeEis (a k n h b : Bool) : let p : Persoon Nat := { voorbeeldJarig with nederlander := false }
    art_Y32_registreren p peildagen2022 raad2026 ⟨a, k, n, h⟩ raad2026.kandidaatstelling b = true ↔ a = true ∧ k = true ∧ n = true ∧ h = true ∧ b = false := by
  cases a <;> cases k <;> cases n <;> cases h <;> cases b <;> decide +kernel

end Wetgeving.Kieswet
