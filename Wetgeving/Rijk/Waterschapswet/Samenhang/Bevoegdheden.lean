import Wetgeving.Rijk.Provinciewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.Provinciewet.H09.Staten
import Wetgeving.Rijk.Provinciewet.H11.Commissaris
import Wetgeving.Rijk.Provinciewet.H11a.Rekenkameronderzoek
import Wetgeving.Rijk.Provinciewet.H18.Vernietiging
import Wetgeving.Rijk.Waterschapswet.H11.DagelijksBestuurEnVoorzitter
import Wetgeving.Rijk.Waterschapswet.H12a.Rekenkameronderzoek
import Wetgeving.Rijk.Waterschapswet.H21.Vernietiging

/-!
# De bevoegdheden en het toezicht van waterschap, provincie en gemeente naast elkaar (titel III en V)

Per regel staat hier het bewijs dat de drie wetten hetzelfde zeggen, of waar zij verschillen.
-/

namespace Wetgeving.Waterschapswet

/-- Art. 59 is art. 118 en 119 Provinciewet, en art. 121 en 122 Gemeentewet; alleen kan een waterschapsbepaling, net als een gemeentelijke, ook door een provinciale verordening vervallen. -/
theorem art59_alsProvinciewet (b : Gemeentewet.Verordeningsbepaling) : verordeningsbepalingGeldt b = Provinciewet.verordeningsbepalingGeldt b ∧ art59_lid2_vervallen b = b.vervallen := by
  obtain ⟨x, y, z⟩ := b
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl⟩

/-- **De provincie vervangt een waterschap makkelijker dan het Rijk een provincie.** Van gedeputeerde staten vraagt art. 60 alleen een termijn; voor de minister gelden daarnaast een besluit, publicatie en regels over de uitvoering (art. 121–121f Provinciewet). In allebei
blijft een eigen taak buiten schot. -/
theorem art60_naastProvinciewet : (Verzuim.mk false true true true true).voorziener = none ∧ Provinciewet.art121_magUitvoeren { verwaarlozing := ⟨.autonomie, true⟩, termijn := 10, spoed := true } 11 = false ∧
    (Verzuim.mk true true true false true).voorziener = some .gedeputeerdeStaten ∧ Provinciewet.art121_magUitvoeren { verwaarlozing := ⟨.medebewind, true⟩, termijn := 10 } 11 = true := by decide

/-- Art. 79: dezelfde verplichte verordening als bij de provincie; ook daar kunnen bewoners een taak overnemen. -/
theorem art79_alsProvinciewet (p : Gemeentewet.Participatieregeling) (s o : Bool) : art79_volledig p = Provinciewet.art147_volledig p ∧ art79_afdeling3_4 p = Provinciewet.art147_afdeling3_4 p ∧ art79_lid3_overneembaar s = Provinciewet.art147_lid3_overneembaar .medebewind o s ∧
    Provinciewet.art147_lid3_overneembaar .autonomie false false = false := by cases s <;> cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Een keur kan niet zwaarder straffen dan een provinciale verordening, maar wie het binnen een jaar weer doet, wordt alleen bij het waterschap zwaarder gestraft.** -/
theorem art81_alsProvinciewet (s : WetboekVanStrafrecht.Strafbedreiging) (l : List WetboekVanStrafrecht.BijkomendeStraf) (v : Veroordeling) (d : Dag) (h : v.recidive d = true) : art81_maximum = Provinciewet.art150_maximum ∧
    art81_toegestaan s l = Provinciewet.art150_toegestaan s l ∧ art81_lid2_feitsoort = Provinciewet.art150_lid2_feitsoort ∧ art81_hechtenis art81_maximum [v] d = Provinciewet.art150_maximum.hechtenis.map (2 * ·.inDagen) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [art81_hechtenis, h, art81_maximum, Provinciewet.art150_maximum]

/-- **Leges heffen kan het dagelijks bestuur niet overnemen, bij de provincie kan dat wel.** Begroting en jaarrekening blijven overal bij de volksvertegenwoordiging, en geen van beide wetten beschermt de instelling van de rekenkamer. -/
theorem art83_naastProvinciewet : BevoegdheidAB.heffen.overdraagbaar false = false ∧ (Provinciewet.Statenbevoegdheid.genoemd "223").overdraagbaar false = true ∧ (Provinciewet.Statenbevoegdheid.genoemd "79a").overdraagbaar false = true ∧ BevoegdheidAB.rekenkamer.overdraagbaar false = true ∧
    BevoegdheidAB.begroting.overdraagbaar false = (Provinciewet.Statenbevoegdheid.genoemd "193").overdraagbaar false := by decide +kernel

/-- **Statenleden horen uit zichzelf wat zij nodig hebben, waterschapsbestuurders moeten het vragen.** -/
theorem inlichten_naastProvinciewet (s : Bool) : Provinciewet.moetVerstrekken s .nodigVoorTaakRaad = true ∧ moetVerstrekken s .nodigVoorTaakRaad = false ∧ Provinciewet.moetVerstrekken s .doorLeden = moetVerstrekken s .doorLeden := by cases s <;> decide

/-- **Een commissaris wijst zelf een vertegenwoordiger aan, een voorzitter van een waterschap heeft instemming nodig.** -/
theorem art95_naastProvinciewet : Provinciewet.art176_vertegenwoordiger 1 (some 2) = 2 ∧ art95_vertegenwoordigt 1 (some 2) false 2 = false ∧ art95_vertegenwoordigt 1 (some 2) true 2 = true := by decide

/-- Art. 97a–97d: de rekenkamer van een waterschap kan wat die van een provincie kan. -/
theorem rekenkamer_alsProvinciewet (i : Gemeentewet.Instelling) (s : Gemeentewet.Instellingsstap) (q : Gemeentewet.Onderzoeksvraag) (j f : Bool) : instellingOnderzoekbaar i j f = Provinciewet.instellingOnderzoekbaar i j f ∧ stapToegestaan i s = Provinciewet.stapToegestaan i s ∧
    art97a_voorRekenkamer q = Provinciewet.art183_voorRekenkamer q := ⟨by cases i <;> rfl, by cases s <;> cases i <;> rfl, by cases q <;> rfl⟩

/-- Art. 158 met 266 Provinciewet: dezelfde stilstand van vier weken, met gedeputeerde staten op de plaats van de minister. -/
theorem art158_alsProvinciewet (m : Gemeentewet.Vernietigingsmededeling) (d k : Dag) (u : Bool) : art158_uitvoering m d = Provinciewet.art266_uitvoering m d ∧ art158_meldtAan u = Provinciewet.art266_meldtAan u ∧ art158_vierWeken d = Provinciewet.art266_vierWeken d ∧
    (art158_tijdig k d = true → (Provinciewet.art266_uiterlijk k).any (d ≤ ·) = true) := by
  refine ⟨?_, rfl, rfl, fun h => ?_⟩
  · simp only [art158_uitvoering, Provinciewet.art266_uitvoering, Bool.and_comm, Bool.or_comm]
  · simp only [art158_tijdig, Bool.and_eq_true] at h; exact h.2

/-- **Na vernietiging moet een waterschap altijd opnieuw besluiten; een provincie niet als het koninklijk besluit dat bepaalt.** -/
theorem art163_naastProvinciewet (r : Bool) : art163_voldaan false r = false ∧ Provinciewet.moetOpnieuwBesluiten { geenNieuwBesluit := true } = false := by cases r <;> decide

/-- Provinciale staten kunnen van een waterschapsbestuur medewerking vorderen (art. 146 Provinciewet), en art. 56 lid 2 maakt het daartoe bevoegd. Een ministeriële regeling kan dat niet. -/
theorem art56_provinciewet146 (w : Bool) : (Bevoegdheidsbron.gevorderd .provincialeVerordening).bevoegd = true ∧ Provinciewet.art146_magVorderen true w .waterschapsbestuur = w ∧ (Bevoegdheidsbron.gevorderd .ministerieleRegeling).bevoegd = false := by cases w <;> decide

end Wetgeving.Waterschapswet
