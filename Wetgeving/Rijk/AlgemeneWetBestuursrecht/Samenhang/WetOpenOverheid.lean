import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Advisering
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.OpenbareVoorbereiding
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Horen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Partijen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H09.Ombudsman
import Wetgeving.Rijk.WetOpenOverheid.H04.Verzoek
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage

/-!
# De Algemene wet bestuursrecht en de Wet open overheid

De Awb laat op zes plaatsen de Woo beslissen wat geheim mag blijven: bij adviezen (art. 3:7), het ontwerpbesluit (3:11), de hoorzitting (7:4),
de rechter (8:29) en de ombudsman (9:36 en 9:36a). Steeds vullen wij de uitkomst van de Woo in.
-/

namespace Wetgeving.Awb

open Wetgeving.WetOpenOverheid (Belang Passage Informatiesoort Uitzonderingsgrond art5_1_achterwege)

/-- **Een adviseur krijgt alle uitstootgegevens die hij nodig heeft.** Art. 5.1 Woo geeft daarvoor nooit een grond om iets weg te laten. -/
theorem art3_7_uitstootgegevens {G : Type} [DecidableEq G] (nodig verstrekt : List G) (belangen : G → List Belang)
    (h : art3_7_voldaan nodig verstrekt (fun g => art5_1_achterwege .emissies (belangen g)) = true) : ∀ g ∈ nodig, g ∈ verstrekt := by
  simpa [art3_7_voldaan, WetOpenOverheid.art5_1_emissies] using h

/-- Bij andere gegevens mag een adviseur iets missen, maar alleen als er een belang van art. 5.1 Woo is aan te wijzen. -/
theorem art3_7_weglatenHeeftGrond {G : Type} [DecidableEq G] (nodig verstrekt : List G) (s : Informatiesoort) (belangen : G → List Belang)
    (h : art3_7_voldaan nodig verstrekt (fun g => art5_1_achterwege s (belangen g)) = true) (g : G) (hg : g ∈ nodig) (hv : g ∉ verstrekt) :
    ∃ b ∈ belangen g, b.grond.magWeigeren s b.openbaarheidWeegtOp = true := by
  have := List.all_eq_true.mp h g hg
  simpa [hv, art5_1_achterwege] using this

/-- **Bij een ontwerpbesluit liggen de uitstootgegevens altijd ter inzage**, welk belang het bestuursorgaan er ook tegen inbrengt. -/
theorem art3_11_uitstootgegevens (s : Art3_11_Stuk) (l : List Belang) (hw : s.wooUitzondering = art5_1_achterwege .emissies l)
    (hn : s.nodig = true) (hm : s.mededelingVoorgeschreven = false) (h : s.inOrde = true) : s.terInzage = true := by
  rw [WetOpenOverheid.art5_1_emissies] at hw
  simpa [Art3_11_Stuk.inOrde, hw, hn, hm] using h

/-- **In bezwaar kan het bestuursorgaan een stuk alleen geheimhouden als het ook een Woo-verzoek zou mogen weigeren.** Gewichtige redenen alleen zijn
niet genoeg. -/
theorem art7_4_geheimHeeftWooReden (g : Geheimhouding) (p : Passage) (hw : g.openbaarVolgensWoo = p.moetOpenbaar) (h : g.toegestaan = true) :
    p.moetOpenbaar = false := by
  rw [← hw]; revert h
  simp only [Geheimhouding.toegestaan, Bool.and_eq_true, Bool.not_eq_true']
  exact fun h => h.1.2

/-- **Een burger mag voor de rechter iets geheimhouden dat de overheid moet laten zien.** Art. 8:29 lid 2 bindt alleen bestuursorganen aan de Woo. -/
theorem art8_29_alleenOverheidGebonden (p : Passage) (h : p.moetOpenbaar = true) (s : Afscherming) (t : Bool) :
    ({ soort := s, gewichtigeRedenen := true, bestuursorgaan := true, openbaarVolgensWoo := p.moetOpenbaar, toestemming := t } :
        Afschermverzoek).gerechtvaardigd = false ∧
      ({ soort := s, gewichtigeRedenen := true, bestuursorgaan := false, openbaarVolgensWoo := p.moetOpenbaar, toestemming := t } :
        Afschermverzoek).gerechtvaardigd = true := by
  simp [Afschermverzoek.gerechtvaardigd, h]

/-- Een rapport van de ombudsman bevat alleen passages waarvoor geen grond van art. 5.1 Woo geldt. -/
@[artikel "9:36" 1]
def art9_36_rapportSchoon (passages : List Passage) : Bool := passages.all fun p => !art5_1_achterwege p.soort p.belangen

/-- **De ombudsman mag nooit een staatsgeheim of vertrouwelijke bedrijfsgegevens in zijn rapport zetten**, hoe belangrijk openbaarheid ook is. Bij de
gronden van lid 2 mag hij dat wel zodra openbaarheid opweegt. -/
theorem art9_36_absoluut (r : Ombudsrapport) (l : List Passage) (hr : r.uitzonderingenWooInAcht = art9_36_rapportSchoon l) (h : r.inOrde = true)
    (p : Passage) (hp : p ∈ l) (hs : p.soort = .gewoon) (b : Belang) (hb : b ∈ p.belangen) :
    b.grond ≠ .veiligheidStaat ∧ (∀ e, b.grond ≠ .vertrouwelijkeBedrijfsgegevens e) := by
  have hw : art9_36_rapportSchoon l = true := by
    rw [← hr]; simp only [Ombudsrapport.inOrde, Bool.and_eq_true] at h; exact h.1.1.2
  have h1 := List.all_eq_true.mp hw p hp
  simp only [art5_1_achterwege, Bool.not_eq_true', List.any_eq_false, hs] at h1
  have h2 := h1 b hb
  refine ⟨fun hg => h2 ?_, fun e hg => h2 ?_⟩ <;> rw [hg] <;> rfl

/-- **Een Woo-verzoek aan de ombudsman om stukken van een bestuursorgaan komt bij dat bestuursorgaan uit.** Volgens de Woo zelf zou de ombudsman beslissen,
want het stuk berust bij hem; art. 9:36a gaat voor en staat daarom in de bijlage bij de Woo. -/
theorem art9_36a_gaatVoorWoo (o : Ombudsonderzoek) (v : WetOpenOverheid.Verzoek) :
    WetOpenOverheid.art4_2_vervolg v .bijOrgaanZelf = .beslissen ∧ art9_36a_doorzenden o true = true ∧
      (WetOpenOverheid.bijlageVan "Algemene wet bestuursrecht").length = 1 := ⟨rfl, rfl, by decide +kernel⟩

end Wetgeving.Awb
